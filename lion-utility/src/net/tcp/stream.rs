// Trusted glue: a real TcpStream wrapping the verified IoKernel. This whole
// module is the trust boundary (mio sockets, real syscalls, Pin/Waker, the
// reactor) — `verus::trusted` under Verus, plain Rust under cargo. The kernel's
// verified poll_step/new/drop_step are invoked at exactly the points where the
// real reactor effects happen (register / set_waker / deregister), so the logical
// event log it maintains stays faithful to the real I/O.
#![cfg_attr(verus_keep_ghost, verus::trusted)]

use crate::net::addr::ToSocketAddrs;
use crate::net::tcp::kernel::{IoAction, IoKernel};
use crate::net::tcp::method::IoMethod;
use lion_executor::reactor_waker;
use lion_reactor::{Interest, IoResult, ReactorHandle, IoResource, Source, Waker};
use std::future::Future;
use std::io::{ErrorKind, Read, Result, Write};
use std::net::SocketAddr;
use std::os::unix::io::{AsRawFd, RawFd};
use std::pin::Pin;
use std::sync::{Arc, Mutex, PoisonError};
use std::task::{Context, Poll};
use tokio::io::{AsyncRead, AsyncWrite, ReadBuf};

pub struct TcpStream {
  inner: mio::net::TcpStream,
  resource: Arc<IoResource>,
  kernel: Mutex<IoKernel>,
}

impl TcpStream {
  pub async fn connect<A: ToSocketAddrs>(addr: A) -> Result<TcpStream> {
    let addrs = addr.to_socket_addrs()?;
    let mut last_err = None;
    for addr in addrs {
      match mio::net::TcpStream::connect(addr) {
        Ok(stream) => return Connect::new(stream)?.await,
        Err(e) => last_err = Some(e),
      }
    }
    Err(last_err.unwrap_or_else(|| {
      std::io::Error::new(ErrorKind::InvalidInput, "could not resolve to any addresses")
    }))
  }

  pub fn from_std(stream: std::net::TcpStream) -> Result<TcpStream> {
    stream.set_nonblocking(true)?;
    Self::from_mio(mio::net::TcpStream::from_std(stream))
  }

  pub(crate) fn from_mio(mut stream: mio::net::TcpStream) -> Result<TcpStream> {
    let handle = ReactorHandle::new();
    let mut source = Source::new(&mut stream);
    let resource = match handle.register_io_resource(&mut source, Interest::READABLE_WRITABLE) {
      IoResult::Ok(resource) => resource,
      IoResult::Err(e) => return Err(std::io::Error::new(ErrorKind::Other, format!("{:?}", e))),
    };
    let kernel = Mutex::new(IoKernel::new(resource.id().0));
    Ok(TcpStream { inner: stream, resource, kernel })
  }

  pub fn local_addr(&self) -> Result<SocketAddr> { self.inner.local_addr() }
  pub fn peer_addr(&self) -> Result<SocketAddr> { self.inner.peer_addr() }
  pub fn set_nodelay(&self, nodelay: bool) -> Result<()> { self.inner.set_nodelay(nodelay) }
  pub fn nodelay(&self) -> Result<bool> { self.inner.nodelay() }

  pub fn poll_read_ready(&self, cx: &mut Context<'_>) -> Poll<Result<()>> {
    if self.resource.readiness().is_readable() {
      Poll::Ready(Ok(()))
    } else {
      let waker = Waker::from_std(reactor_waker(cx));
      ReactorHandle::new().set_waker(&self.resource, Interest::READABLE, waker);
      Poll::Pending
    }
  }

  /// `f` must do I/O on this socket, and say `WouldBlock` only if the OS did, for `interest`.
  pub fn try_io<R>(&self, interest: tokio::io::Interest, f: impl FnOnce() -> Result<R>) -> Result<R> {
    let seen = self.resource.readiness();
    match f() {
      Ok(v) => Ok(v),
      Err(e) if e.kind() == ErrorKind::WouldBlock => {
        if interest.is_readable() {
          self.resource.clear_readable(seen);
        }
        if interest.is_writable() {
          self.resource.clear_writable(seen);
        }
        Err(e)
      }
      Err(e) => Err(e),
    }
  }
}

impl AsRawFd for TcpStream {
  fn as_raw_fd(&self) -> RawFd {
    self.inner.as_raw_fd()
  }
}

impl std::fmt::Debug for TcpStream {
  fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    f.debug_struct("TcpStream").field("fd", &self.inner.as_raw_fd()).finish()
  }
}

/// `poll_step` of a socket that several threads may poll at once. Under the lock, the kernel sees
/// one poll at a time, as proven, in the order of its decisions, not of the system calls.
pub(crate) fn step_shared(
  kernel: &Mutex<IoKernel>,
  method: IoMethod,
  was_ready: bool,
  would_block: bool,
) -> IoAction {
  let mut kernel = kernel.lock().unwrap_or_else(PoisonError::into_inner);
  kernel.poll_step(method, was_ready, would_block)
}

/// `decide` is the kernel's `poll_step`, which needs the lock only if the stream is split.
impl TcpStream {
  fn poll_read_with(
    mut inner: &mio::net::TcpStream,
    resource: &Arc<IoResource>,
    cx: &mut Context<'_>,
    buf: &mut ReadBuf<'_>,
    decide: impl FnOnce(bool, bool) -> IoAction,
  ) -> Poll<Result<()>> {
    let handle = ReactorHandle::new();

    // Observe the raw facts; the kernel decides Arm vs Complete.
    let seen = resource.readiness();
    let was_ready = seen.is_readable();
    let mut would_block = false;
    let mut completed: Poll<Result<()>> = Poll::Ready(Ok(()));
    if was_ready {
      let unfilled = unsafe {
        let u = buf.unfilled_mut();
        std::slice::from_raw_parts_mut(u.as_mut_ptr() as *mut u8, u.len())
      };
      let len = unfilled.len();
      match inner.read(unfilled) {
        Ok(n) => {
          if 0 < n && n < len { resource.clear_readable(seen); }
          unsafe { buf.assume_init(n); }
          buf.advance(n);
          completed = Poll::Ready(Ok(()));
        }
        Err(ref e) if e.kind() == ErrorKind::WouldBlock => {
          would_block = true;
          resource.clear_readable(seen);
        }
        Err(e) => { completed = Poll::Ready(Err(e)); }
      }
    }

    match decide(was_ready, would_block) {
      IoAction::Arm => {
        let waker = Waker::from_std(reactor_waker(cx));
        handle.set_waker(resource, Interest::READABLE, waker);
        Poll::Pending
      }
      IoAction::Complete => completed,
    }
  }

  fn poll_write_with(
    mut inner: &mio::net::TcpStream,
    resource: &Arc<IoResource>,
    cx: &mut Context<'_>,
    buf: &[u8],
    decide: impl FnOnce(bool, bool) -> IoAction,
  ) -> Poll<Result<usize>> {
    let handle = ReactorHandle::new();

    let seen = resource.readiness();
    let was_ready = seen.is_writable();
    let mut would_block = false;
    let mut completed: Poll<Result<usize>> = Poll::Ready(Ok(0));
    if was_ready {
      let len = buf.len();
      match inner.write(buf) {
        Ok(n) => {
          if 0 < n && n < len { resource.clear_writable(seen); }
          completed = Poll::Ready(Ok(n));
        }
        Err(ref e) if e.kind() == ErrorKind::WouldBlock => {
          would_block = true;
          resource.clear_writable(seen);
        }
        Err(e) => { completed = Poll::Ready(Err(e)); }
      }
    }

    match decide(was_ready, would_block) {
      IoAction::Arm => {
        let waker = Waker::from_std(reactor_waker(cx));
        handle.set_waker(resource, Interest::WRITABLE, waker);
        Poll::Pending
      }
      IoAction::Complete => completed,
    }
  }
}

impl AsyncRead for TcpStream {
  fn poll_read(self: Pin<&mut Self>, cx: &mut Context<'_>, buf: &mut ReadBuf<'_>) -> Poll<Result<()>> {
    let TcpStream { inner, resource, kernel } = self.get_mut();
    let kernel = kernel.get_mut().unwrap_or_else(PoisonError::into_inner);
    Self::poll_read_with(inner, resource, cx, buf, |ready, block| {
      kernel.poll_step(IoMethod::Read, ready, block)
    })
  }
}

impl AsyncWrite for TcpStream {
  fn poll_write(self: Pin<&mut Self>, cx: &mut Context<'_>, buf: &[u8]) -> Poll<Result<usize>> {
    let TcpStream { inner, resource, kernel } = self.get_mut();
    let kernel = kernel.get_mut().unwrap_or_else(PoisonError::into_inner);
    Self::poll_write_with(inner, resource, cx, buf, |ready, block| {
      kernel.poll_step(IoMethod::Write, ready, block)
    })
  }

  fn poll_flush(self: Pin<&mut Self>, _cx: &mut Context<'_>) -> Poll<Result<()>> {
    Poll::Ready(Ok(()))
  }

  fn poll_shutdown(self: Pin<&mut Self>, _cx: &mut Context<'_>) -> Poll<Result<()>> {
    self.inner.shutdown(std::net::Shutdown::Write)?;
    Poll::Ready(Ok(()))
  }
}

// ── into_split: two owned halves sharing one TcpStream (hence one IoKernel) ──
pub struct OwnedReadHalf {
  inner: Arc<TcpStream>,
}

pub struct OwnedWriteHalf {
  inner: Arc<TcpStream>,
}

impl TcpStream {
  pub fn into_split(self) -> (OwnedReadHalf, OwnedWriteHalf) {
    let arc = Arc::new(self);
    (OwnedReadHalf { inner: arc.clone() }, OwnedWriteHalf { inner: arc })
  }
}

impl AsyncRead for OwnedReadHalf {
  fn poll_read(self: Pin<&mut Self>, cx: &mut Context<'_>, buf: &mut ReadBuf<'_>) -> Poll<Result<()>> {
    let TcpStream { inner, resource, kernel } = &*self.inner;
    TcpStream::poll_read_with(inner, resource, cx, buf, |ready, block| {
      step_shared(kernel, IoMethod::Read, ready, block)
    })
  }
}

impl AsyncWrite for OwnedWriteHalf {
  fn poll_write(self: Pin<&mut Self>, cx: &mut Context<'_>, buf: &[u8]) -> Poll<Result<usize>> {
    let TcpStream { inner, resource, kernel } = &*self.inner;
    TcpStream::poll_write_with(inner, resource, cx, buf, |ready, block| {
      step_shared(kernel, IoMethod::Write, ready, block)
    })
  }
  fn poll_flush(self: Pin<&mut Self>, _cx: &mut Context<'_>) -> Poll<Result<()>> {
    Poll::Ready(Ok(()))
  }
  fn poll_shutdown(self: Pin<&mut Self>, _cx: &mut Context<'_>) -> Poll<Result<()>> {
    self.inner.inner.shutdown(std::net::Shutdown::Write)?;
    Poll::Ready(Ok(()))
  }
}

impl Drop for TcpStream {
  fn drop(&mut self) {
    let handle = ReactorHandle::new();
    let mut source = Source::new(&mut self.inner);
    // SAFETY: `inner` was registered with it, and is dropped only once.
    let _ = unsafe { handle.deregister_io_resource(&self.resource, &mut source) };
    self.kernel.get_mut().unwrap_or_else(PoisonError::into_inner).drop_step();
  }
}

pub(crate) struct Connect {
  stream: Option<TcpStream>,
}

impl Connect {
  pub(crate) fn from_mio(mio_stream: mio::net::TcpStream) -> Result<Self> {
    Self::new(mio_stream)
  }

  fn new(mut mio_stream: mio::net::TcpStream) -> Result<Self> {
    let handle = ReactorHandle::new();
    let mut source = Source::new(&mut mio_stream);
    let resource = match handle.register_io_resource(&mut source, Interest::READABLE_WRITABLE) {
      IoResult::Ok(resource) => resource,
      IoResult::Err(e) => return Err(std::io::Error::new(ErrorKind::Other, format!("{:?}", e))),
    };
    let kernel = Mutex::new(IoKernel::new(resource.id().0));
    Ok(Connect { stream: Some(TcpStream { inner: mio_stream, resource, kernel }) })
  }
}

impl Future for Connect {
  type Output = Result<TcpStream>;

  fn poll(mut self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<Self::Output> {
    let stream = self.stream.as_ref().expect("Connect polled after completion");
    let handle = ReactorHandle::new();

    let seen = stream.resource.readiness();
    if seen.is_writable() {
      if let Some(e) = stream.inner.take_error()? {
        return Poll::Ready(Err(e));
      }
      match stream.inner.peer_addr() {
        // Connected: KEEP the writable flag. The socket is genuinely writable
        // right now, and under edge-triggered epoll the connect-completion
        // edge is the last writable edge until a full send buffer drains —
        // clearing here would send the first poll_write into a wait for an
        // edge that never comes (the zoo-004 lost-wakeup hang: the two-poll
        // connect path consumed the real edge's flag and wedged the client
        // task forever). poll_write's own WouldBlock path clears + arms with
        // drain justification, which is the only ET-safe place to do it.
        Ok(_) => return Poll::Ready(Ok(self.stream.take().unwrap())),
        Err(ref e) if e.kind() == ErrorKind::NotConnected => {
          // Not connected yet: the flag we saw was the optimistic init (or a
          // stale signal); consume it before arming so the next wake is
          // edge-driven.
          stream.resource.clear_writable(seen);
        }
        Err(e) => return Poll::Ready(Err(e)),
      }
    }

    let waker = Waker::from_std(reactor_waker(cx));
    handle.set_waker(&stream.resource, Interest::WRITABLE, waker);
    Poll::Pending
  }
}
