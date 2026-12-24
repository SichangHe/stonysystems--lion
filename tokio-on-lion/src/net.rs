use std::io::IoSlice;
use std::os::fd::{AsFd, AsRawFd, BorrowedFd, OwnedFd, RawFd};
use std::path::Path;
use std::pin::Pin;
use std::task::{Context, Poll};

use crate::io::{AsyncRead, AsyncWrite, ReadBuf, Result};

pub use lion::net::{TcpListener, TcpSocket, TcpStream};
pub use lion_utility::net::lookup_host;

pub mod unix {
  /// Of a `UnixListener`, so there is none.
  #[derive(Debug)]
  pub enum SocketAddr {}
}

/// Only pairs, as `signal-hook-tokio` needs them: its handler writes to one end, and a task reads the other.
///
/// Lion's `TcpStream` passes each operation to the OS, which takes the kind of socket from the descriptor. So a
/// Unix socket in there is read and watched as any other one. Only its addresses would fail, and they are not offered here.
#[derive(Debug)]
pub struct UnixStream(TcpStream);

impl UnixStream {
  pub fn pair() -> Result<(UnixStream, UnixStream)> {
    let (a, b) = std::os::unix::net::UnixStream::pair()?;
    let new = |end| TcpStream::from_std(OwnedFd::from(end).into()).map(UnixStream);
    Ok((new(a)?, new(b)?))
  }

  /// `tokio-postgres` names this for databases with a path as host.
  ///
  /// # Panics
  ///
  /// Always.
  pub async fn connect(path: impl AsRef<Path>) -> Result<UnixStream> {
    panic!("tokio-on-lion cannot connect to the Unix socket {}: use TCP", path.as_ref().display())
  }
}

impl AsyncRead for UnixStream {
  fn poll_read(mut self: Pin<&mut Self>, cx: &mut Context<'_>, buf: &mut ReadBuf<'_>) -> Poll<Result<()>> {
    Pin::new(&mut self.0).poll_read(cx, buf)
  }
}

impl AsyncWrite for UnixStream {
  fn poll_write(mut self: Pin<&mut Self>, cx: &mut Context<'_>, buf: &[u8]) -> Poll<Result<usize>> {
    Pin::new(&mut self.0).poll_write(cx, buf)
  }

  fn poll_write_vectored(mut self: Pin<&mut Self>, cx: &mut Context<'_>, bufs: &[IoSlice<'_>]) -> Poll<Result<usize>> {
    Pin::new(&mut self.0).poll_write_vectored(cx, bufs)
  }

  fn is_write_vectored(&self) -> bool {
    self.0.is_write_vectored()
  }

  fn poll_flush(mut self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<Result<()>> {
    Pin::new(&mut self.0).poll_flush(cx)
  }

  fn poll_shutdown(mut self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<Result<()>> {
    Pin::new(&mut self.0).poll_shutdown(cx)
  }
}

impl AsRawFd for UnixStream {
  fn as_raw_fd(&self) -> RawFd {
    self.0.as_raw_fd()
  }
}

impl AsFd for UnixStream {
  fn as_fd(&self) -> BorrowedFd<'_> {
    self.0.as_fd()
  }
}

/// Axum implements a trait for it. There is no way to make one, so its methods never run.
#[derive(Debug)]
pub enum UnixListener {}

impl UnixListener {
  pub async fn accept(&self) -> Result<(UnixStream, unix::SocketAddr)> {
    match *self {}
  }

  pub fn local_addr(&self) -> Result<unix::SocketAddr> {
    match *self {}
  }
}
