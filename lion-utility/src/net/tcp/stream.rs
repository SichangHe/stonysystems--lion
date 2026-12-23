// Trusted glue: a real TcpStream wrapping the verified IoKernel. This whole
// module is the trust boundary (mio sockets, real syscalls, Pin/Waker, the
// reactor) — `verus::trusted` under Verus, plain Rust under cargo. The kernel's
// verified poll_step/new/drop_step are invoked at exactly the points where the
// real reactor effects happen (register / set_waker / deregister), so the logical
// event log it maintains stays faithful to the real I/O.
#![cfg_attr(verus_keep_ghost, verus::trusted)]

use lion_executor::coop;
use crate::net::addr::{resolve, ToSocketAddrs};
use crate::net::tcp::kernel::{IoAction, IoKernel};
use crate::net::tcp::method::IoMethod;
use lion_executor::reactor_waker;
use lion_reactor::{Interest, IoResult, ReactorHandle, IoResource, Source, Waker};
use std::cell::UnsafeCell;
use std::future::Future;
use std::io::{ErrorKind, Read, Result, Write};
use std::net::SocketAddr;
use std::os::unix::io::{AsRawFd, RawFd};
use std::pin::Pin;
use std::sync::Arc;
use std::task::{Context, Poll};
use tokio::io::{AsyncRead, AsyncWrite, ReadBuf};

pub struct TcpStream {
  inner: mio::net::TcpStream,
  resource: Arc<IoResource>,
  kernel: IoKernel,
}

impl TcpStream {
  pub async fn connect<A: ToSocketAddrs>(addr: A) -> Result<TcpStream> {
    let addrs = resolve(addr).await?;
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
    let kernel = IoKernel::new(resource.id().0);
    Ok(TcpStream { inner: stream, resource, kernel })
  }

  pub fn local_addr(&self) -> Result<SocketAddr> { self.inner.local_addr() }
  pub fn peer_addr(&self) -> Result<SocketAddr> { self.inner.peer_addr() }
  pub fn set_nodelay(&self, nodelay: bool) -> Result<()> { self.inner.set_nodelay(nodelay) }
  pub fn nodelay(&self) -> Result<bool> { self.inner.nodelay() }

  /// Only the last task that called this or `poll_read` is woken.
  pub fn poll_read_ready(&self, cx: &mut Context<'_>) -> Poll<Result<()>> {
    if self.resource.is_readable() {
      Poll::Ready(Ok(()))
    } else {
      let waker = Waker::from_std(reactor_waker(cx));
      ReactorHandle::new().set_waker(&self.resource, Interest::READABLE, waker);
      Poll::Pending
    }
  }

  pub fn try_io<R, I>(&self, _interest: I, f: impl FnOnce() -> Result<R>) -> Result<R> {
    match f() {
      Ok(v) => Ok(v),
      Err(e) if e.kind() == ErrorKind::WouldBlock => {
        self.resource.clear_readable();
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

impl AsyncRead for TcpStream {
  fn poll_read(self: Pin<&mut Self>, cx: &mut Context<'_>, buf: &mut ReadBuf<'_>) -> Poll<Result<()>> {
    coop::limited(cx, |cx| {
      let this = self.get_mut();
      let handle = ReactorHandle::new();

      // Observe the raw facts; the kernel decides Arm vs Complete.
      let was_ready = this.resource.is_readable();
      let mut would_block = false;
      let mut completed: Poll<Result<()>> = Poll::Ready(Ok(()));
      if was_ready {
        let unfilled = unsafe {
          let u = buf.unfilled_mut();
          std::slice::from_raw_parts_mut(u.as_mut_ptr() as *mut u8, u.len())
        };
        let len = unfilled.len();
        match this.inner.read(unfilled) {
          Ok(n) => {
            if 0 < n && n < len { this.resource.clear_readable(); }
            unsafe { buf.assume_init(n); }
            buf.advance(n);
            completed = Poll::Ready(Ok(()));
          }
          Err(ref e) if e.kind() == ErrorKind::WouldBlock => {
            would_block = true;
            this.resource.clear_readable();
          }
          Err(e) => { completed = Poll::Ready(Err(e)); }
        }
      }

      match this.kernel.poll_step(IoMethod::Read, was_ready, would_block) {
        IoAction::Arm => {
          let waker = Waker::from_std(reactor_waker(cx));
          handle.set_waker(&this.resource, Interest::READABLE, waker);
          Poll::Pending
        }
        IoAction::Complete => completed,
      }
    })
  }
}

impl AsyncWrite for TcpStream {
  fn poll_write(self: Pin<&mut Self>, cx: &mut Context<'_>, buf: &[u8]) -> Poll<Result<usize>> {
    coop::limited(cx, |cx| {
      let this = self.get_mut();
      let handle = ReactorHandle::new();

      let was_ready = this.resource.is_writable();
      let mut would_block = false;
      let mut completed: Poll<Result<usize>> = Poll::Ready(Ok(0));
      if was_ready {
        let len = buf.len();
        match this.inner.write(buf) {
          Ok(n) => {
            if 0 < n && n < len { this.resource.clear_writable(); }
            completed = Poll::Ready(Ok(n));
          }
          Err(ref e) if e.kind() == ErrorKind::WouldBlock => {
            would_block = true;
            this.resource.clear_writable();
          }
          Err(e) => { completed = Poll::Ready(Err(e)); }
        }
      }

      match this.kernel.poll_step(IoMethod::Write, was_ready, would_block) {
        IoAction::Arm => {
          let waker = Waker::from_std(reactor_waker(cx));
          handle.set_waker(&this.resource, Interest::WRITABLE, waker);
          Poll::Pending
        }
        IoAction::Complete => completed,
      }
    })
  }

  fn poll_flush(self: Pin<&mut Self>, _cx: &mut Context<'_>) -> Poll<Result<()>> {
    Poll::Ready(Ok(()))
  }

  fn poll_shutdown(self: Pin<&mut Self>, _cx: &mut Context<'_>) -> Poll<Result<()>> {
    let this = self.get_mut();
    this.inner.shutdown(std::net::Shutdown::Write)?;
    Poll::Ready(Ok(()))
  }
}

// ── into_split: two owned halves sharing one TcpStream (hence one IoKernel) ──
// thread-per-core ⇒ no cross-thread sharing of a stream ⇒ the UnsafeCell + unsafe
// Send is sound. Both halves' polls go through the SAME verified IoKernel, so this
// adds no new proof obligation — it reuses the stream's verified poll path.
pub struct OwnedReadHalf {
  inner: Arc<UnsafeCell<TcpStream>>,
}

pub struct OwnedWriteHalf {
  inner: Arc<UnsafeCell<TcpStream>>,
}

unsafe impl Send for OwnedReadHalf {}
unsafe impl Send for OwnedWriteHalf {}

impl TcpStream {
  pub fn into_split(self) -> (OwnedReadHalf, OwnedWriteHalf) {
    let arc = Arc::new(UnsafeCell::new(self));
    (OwnedReadHalf { inner: arc.clone() }, OwnedWriteHalf { inner: arc })
  }
}

impl AsyncRead for OwnedReadHalf {
  fn poll_read(self: Pin<&mut Self>, cx: &mut Context<'_>, buf: &mut ReadBuf<'_>) -> Poll<Result<()>> {
    let stream = unsafe { &mut *self.inner.get() };
    Pin::new(stream).poll_read(cx, buf)
  }
}

impl AsyncWrite for OwnedWriteHalf {
  fn poll_write(self: Pin<&mut Self>, cx: &mut Context<'_>, buf: &[u8]) -> Poll<Result<usize>> {
    let stream = unsafe { &mut *self.inner.get() };
    Pin::new(stream).poll_write(cx, buf)
  }
  fn poll_flush(self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<Result<()>> {
    let stream = unsafe { &mut *self.inner.get() };
    Pin::new(stream).poll_flush(cx)
  }
  fn poll_shutdown(self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<Result<()>> {
    let stream = unsafe { &mut *self.inner.get() };
    Pin::new(stream).poll_shutdown(cx)
  }
}

impl Drop for TcpStream {
  fn drop(&mut self) {
    let handle = ReactorHandle::new();
    let mut source = Source::new(&mut self.inner);
    // SAFETY: `inner` was registered with it, and is dropped only once.
    let _ = unsafe { handle.deregister_io_resource(&self.resource, &mut source) };
    self.kernel.drop_step();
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
    let kernel = IoKernel::new(resource.id().0);
    Ok(Connect { stream: Some(TcpStream { inner: mio_stream, resource, kernel }) })
  }
}

impl Future for Connect {
  type Output = Result<TcpStream>;

  fn poll(mut self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<Self::Output> {
    let stream = self.stream.as_ref().expect("Connect polled after completion");
    let handle = ReactorHandle::new();

    if stream.resource.is_writable() {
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
          stream.resource.clear_writable();
        }
        Err(e) => return Poll::Ready(Err(e)),
      }
    }

    let waker = Waker::from_std(reactor_waker(cx));
    handle.set_waker(&stream.resource, Interest::WRITABLE, waker);
    Poll::Pending
  }
}
