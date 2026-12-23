//! Unix sockets, as `tcp` and `udp`.
#![cfg_attr(verus_keep_ghost, verus::trusted)]

use crate::net::datagram::datagram_methods;
use crate::net::io::{readiness_methods, socket_methods, Io, POLLER};
use crate::net::stream::{half_methods, impl_read, impl_write, stream_methods, ReuniteError};
use crate::net::tcp::method::IoMethod;
use std::io::{ErrorKind, IoSlice, IoSliceMut, Read, Result, Write};
use std::mem::MaybeUninit;
use std::net::Shutdown;
use std::path::Path;
use std::pin::Pin;
use std::sync::Arc;
use std::task::{ready, Context, Poll};
use tokio::io::{AsyncRead, AsyncWrite, Interest, ReadBuf, Ready};

pub use std::os::unix::net::SocketAddr;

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

  pub fn pair() -> Result<(UnixStream, UnixStream)> {
    let (a, b) = mio::net::UnixStream::pair()?;
    Ok((Self::from_system(a)?, Self::from_system(b)?))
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
datagram_methods!(UnixDatagram, SocketAddr);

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
