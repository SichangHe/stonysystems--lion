//! Unix sockets, as `tcp` and `udp`.
#![cfg_attr(verus_keep_ghost, verus::trusted)]

use crate::net::datagram::datagram_methods;
use crate::net::io::{read_into, readiness_methods, socket_methods, Io, POLLER};
use crate::net::stream::{half_methods, impl_read, impl_write, stream_methods, ReuniteError};
use crate::net::tcp::method::IoMethod;
use bytes::BufMut;
use std::io::{ErrorKind, IoSlice, IoSliceMut, Read, Result, Write};
use std::net::Shutdown;
use std::os::fd::{AsFd, AsRawFd, BorrowedFd, FromRawFd, IntoRawFd, OwnedFd, RawFd};
use std::path::Path;
use std::pin::Pin;
use std::sync::Arc;
use std::task::{ready, Context, Poll};
use tokio::io::{AsyncRead, AsyncWrite, Interest, ReadBuf, Ready};

pub use std::os::unix::net::SocketAddr;

#[allow(non_camel_case_types)]
pub type uid_t = libc::uid_t;
#[allow(non_camel_case_types)]
pub type gid_t = libc::gid_t;
#[allow(non_camel_case_types)]
pub type pid_t = libc::pid_t;
#[allow(non_camel_case_types)]
pub type mode_t = libc::mode_t;

pub struct UnixStream {
  io: Io<mio::net::UnixStream>,
}

socket_methods!(UnixStream, mio::net::UnixStream, std::os::unix::net::UnixStream, SocketAddr);
readiness_methods!(UnixStream);
stream_methods!(UnixStream, mio::net::UnixStream, SocketAddr);

impl UnixStream {
  pub async fn connect(path: impl AsRef<Path>) -> Result<UnixStream> {
    Self::connected(mio::net::UnixStream::connect(path)?).await
  }

  /// As `connect`, also for addresses that are no path.
  pub async fn connect_addr(addr: &SocketAddr) -> Result<UnixStream> {
    Self::connected(mio::net::UnixStream::connect_addr(addr)?).await
  }

  pub fn pair() -> Result<(UnixStream, UnixStream)> {
    let (a, b) = mio::net::UnixStream::pair()?;
    Ok((Self::from_system(a)?, Self::from_system(b)?))
  }

  /// Who made the other end, or listened there, at that time.
  pub fn peer_cred(&self) -> Result<UCred> {
    let mut cred = libc::ucred { pid: 0, uid: 0, gid: 0 };
    let mut size = size_of_val(&cred) as libc::socklen_t;
    // SAFETY: the OS writes at most `size` bytes to `cred`.
    let result = unsafe {
      libc::getsockopt(self.as_raw_fd(), libc::SOL_SOCKET, libc::SO_PEERCRED, (&raw mut cred).cast(), &mut size)
    };
    if result == -1 {
      return Err(std::io::Error::last_os_error());
    }
    Ok(UCred { pid: cred.pid, uid: cred.uid, gid: cred.gid })
  }
}

/// A process at the other end of a socket.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct UCred {
  pid: libc::pid_t,
  uid: libc::uid_t,
  gid: libc::gid_t,
}

impl UCred {
  pub fn uid(&self) -> libc::uid_t {
    self.uid
  }

  pub fn gid(&self) -> libc::gid_t {
    self.gid
  }

  /// Always there, as this is Linux.
  pub fn pid(&self) -> Option<libc::pid_t> {
    Some(self.pid)
  }
}

pub struct UnixListener {
  io: Io<mio::net::UnixListener>,
}

socket_methods!(UnixListener, mio::net::UnixListener, std::os::unix::net::UnixListener, SocketAddr);

impl UnixListener {
  pub fn bind(path: impl AsRef<Path>) -> Result<UnixListener> {
    Self::from_system(mio::net::UnixListener::bind(path)?)
  }

  /// As `bind`, also for addresses that are no path.
  pub fn bind_addr(addr: &SocketAddr) -> Result<UnixListener> {
    Self::from_system(mio::net::UnixListener::bind_addr(addr)?)
  }

  /// Any number of tasks may accept. Cancel safe.
  pub async fn accept(&self) -> Result<(UnixStream, SocketAddr)> {
    let (stream, addr) = self.io.run(IoMethod::Accept, |listener| listener.accept()).await?;
    Ok((UnixStream::from_system(stream)?, addr))
  }

  /// Only the last task that called this is woken.
  pub fn poll_accept(&self, cx: &mut Context<'_>) -> Poll<Result<(UnixStream, SocketAddr)>> {
    let (stream, addr) = ready!(self.io.poll(cx, POLLER, IoMethod::Accept, |listener, _| listener.accept()))?;
    Poll::Ready(UnixStream::from_system(stream).map(|stream| (stream, addr)))
  }
}

pub struct UnixDatagram {
  io: Io<mio::net::UnixDatagram>,
}

socket_methods!(UnixDatagram, mio::net::UnixDatagram, std::os::unix::net::UnixDatagram, SocketAddr);
readiness_methods!(UnixDatagram);
datagram_methods!(UnixDatagram, mio::net::UnixDatagram, SocketAddr);

impl UnixDatagram {
  pub fn bind(path: impl AsRef<Path>) -> Result<UnixDatagram> {
    Self::from_system(mio::net::UnixDatagram::bind(path)?)
  }

  pub fn unbound() -> Result<UnixDatagram> {
    Self::from_system(mio::net::UnixDatagram::unbound()?)
  }

  pub fn pair() -> Result<(UnixDatagram, UnixDatagram)> {
    let (a, b) = mio::net::UnixDatagram::pair()?;
    Ok((Self::from_system(a)?, Self::from_system(b)?))
  }

  pub fn connect(&self, path: impl AsRef<Path>) -> Result<()> {
    self.io.source().connect(path)
  }

  pub async fn send_to(&self, buf: &[u8], target: impl AsRef<Path>) -> Result<usize> {
    self.io.run(IoMethod::Write, |socket| socket.send_to(buf, target.as_ref())).await
  }

  pub fn try_send_to(&self, buf: &[u8], target: impl AsRef<Path>) -> Result<usize> {
    self.io.try_io(Interest::WRITABLE, |socket| socket.send_to(buf, target.as_ref()))
  }

  pub fn shutdown(&self, how: Shutdown) -> Result<()> {
    self.io.source().shutdown(how)
  }
}

/// A Unix socket that is no stream, listener or datagram socket yet, to set options before.
#[derive(Debug)]
pub struct UnixSocket {
  inner: socket2::Socket,
}

impl UnixSocket {
  pub fn new_stream() -> Result<UnixSocket> {
    Self::new(socket2::Type::STREAM)
  }

  pub fn new_datagram() -> Result<UnixSocket> {
    Self::new(socket2::Type::DGRAM)
  }

  fn new(kind: socket2::Type) -> Result<UnixSocket> {
    Ok(UnixSocket { inner: socket2::Socket::new(socket2::Domain::UNIX, kind.nonblocking(), None)? })
  }

  /// An error with this message if it is not of this kind.
  fn check(&self, kind: socket2::Type, message: &str) -> Result<()> {
    if self.inner.r#type()? == kind { Ok(()) } else { Err(std::io::Error::other(message)) }
  }

  pub fn bind(&self, path: impl AsRef<Path>) -> Result<()> {
    self.inner.bind(&socket2::SockAddr::unix(path)?)
  }

  pub fn listen(self, backlog: u32) -> Result<UnixListener> {
    self.check(socket2::Type::STREAM, "listen cannot be called on a datagram socket")?;
    self.inner.listen(backlog.try_into().unwrap_or(i32::MAX))?;
    UnixListener::from_system(mio::net::UnixListener::from_std(OwnedFd::from(self.inner).into()))
  }

  pub async fn connect(self, path: impl AsRef<Path>) -> Result<UnixStream> {
    self.check(socket2::Type::STREAM, "connect cannot be called on a datagram socket")?;
    match self.inner.connect(&socket2::SockAddr::unix(path)?) {
      Err(e) if e.raw_os_error() != Some(libc::EINPROGRESS) => return Err(e),
      _ => {}
    }
    UnixStream::connected(mio::net::UnixStream::from_std(OwnedFd::from(self.inner).into())).await
  }

  pub fn datagram(self) -> Result<UnixDatagram> {
    self.check(socket2::Type::DGRAM, "datagram cannot be called on a stream socket")?;
    UnixDatagram::from_system(mio::net::UnixDatagram::from_std(OwnedFd::from(self.inner).into()))
  }

  /// To be called before `bind`, so that the path never has other permissions.
  pub fn set_permissions(&self, permissions: Permissions) -> Result<()> {
    if self.inner.local_addr()?.as_pathname().is_some() {
      return Err(std::io::Error::other("set_permissions cannot be called on a bound socket"));
    }
    // SAFETY: only a number and a descriptor that is open.
    match unsafe { libc::fchmod(self.as_raw_fd(), permissions.mode()) } {
      -1 => Err(std::io::Error::last_os_error()),
      _ => Ok(()),
    }
  }
}

impl AsRawFd for UnixSocket {
  fn as_raw_fd(&self) -> RawFd {
    self.inner.as_raw_fd()
  }
}

impl AsFd for UnixSocket {
  fn as_fd(&self) -> BorrowedFd<'_> {
    // SAFETY: open as long as `self`.
    unsafe { BorrowedFd::borrow_raw(self.as_raw_fd()) }
  }
}

impl FromRawFd for UnixSocket {
  unsafe fn from_raw_fd(fd: RawFd) -> UnixSocket {
    // SAFETY: the caller's.
    UnixSocket { inner: unsafe { FromRawFd::from_raw_fd(fd) } }
  }
}

impl IntoRawFd for UnixSocket {
  fn into_raw_fd(self) -> RawFd {
    self.inner.into_raw_fd()
  }
}

/// Of the path that a `UnixSocket` gets.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Permissions {
  mode: mode_t,
}

impl Permissions {
  pub fn from_mode(mode: mode_t) -> Permissions {
    Permissions { mode }
  }

  pub fn mode(&self) -> mode_t {
    self.mode
  }
}
