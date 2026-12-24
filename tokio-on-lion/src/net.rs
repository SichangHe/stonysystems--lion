use std::os::fd::{AsRawFd, OwnedFd, RawFd};
use std::pin::Pin;
use std::task::{Context, Poll};

use crate::io::{AsyncRead, ReadBuf, Result};

pub use lion::net::{TcpListener, TcpSocket, TcpStream};

/// Only what `signal-hook-tokio` needs: its handler writes to one end of a pair, and a task reads the other.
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
}

impl AsyncRead for UnixStream {
  fn poll_read(mut self: Pin<&mut Self>, cx: &mut Context<'_>, buf: &mut ReadBuf<'_>) -> Poll<Result<()>> {
    Pin::new(&mut self.0).poll_read(cx, buf)
  }
}

impl AsRawFd for UnixStream {
  fn as_raw_fd(&self) -> RawFd {
    self.0.as_raw_fd()
  }
}
