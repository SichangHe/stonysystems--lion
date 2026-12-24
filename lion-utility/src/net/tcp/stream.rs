//! `TcpStream` over the verified `IoKernel`, which `Io` runs.
#![cfg_attr(verus_keep_ghost, verus::trusted)]

use crate::net::addr::{first_ok, ToSocketAddrs};
use crate::net::io::{read_into, readiness_methods, socket_methods, Io, POLLER};
use crate::net::stream::{half_methods, impl_read, impl_write, stream_methods, ReuniteError};
use crate::net::tcp::method::IoMethod;
use bytes::BufMut;
use socket2::SockRef;
use std::io::{ErrorKind, IoSlice, IoSliceMut, Read, Result, Write};
use std::net::SocketAddr;
use std::pin::Pin;
use std::sync::Arc;
use std::task::{Context, Poll};
use std::time::Duration;
use tokio::io::{AsyncRead, AsyncWrite, Interest, ReadBuf, Ready};

pub struct TcpStream {
  io: Io<mio::net::TcpStream>,
}

socket_methods!(TcpStream, mio::net::TcpStream, std::net::TcpStream, SocketAddr);
readiness_methods!(TcpStream);
stream_methods!(TcpStream, mio::net::TcpStream, SocketAddr);

impl TcpStream {
  /// Tries the addresses in turn.
  pub async fn connect<A: ToSocketAddrs>(addr: A) -> Result<TcpStream> {
    first_ok(addr, async |addr| Self::connected(mio::net::TcpStream::connect(addr)?).await).await
  }

  /// Reads without taking the data.
  pub async fn peek(&self, buf: &mut [u8]) -> Result<usize> {
    self.io.run(IoMethod::Read, |socket| socket.peek(buf)).await
  }

  pub fn poll_peek(&self, cx: &mut Context<'_>, buf: &mut ReadBuf<'_>) -> Poll<Result<usize>> {
    self.io.poll(cx, POLLER, IoMethod::Read, |socket, _| {
      let n = socket.peek(buf.initialize_unfilled())?;
      buf.advance(n);
      Ok(n)
    })
  }

  pub fn nodelay(&self) -> Result<bool> {
    self.io.source().nodelay()
  }

  pub fn set_nodelay(&self, nodelay: bool) -> Result<()> {
    self.io.source().set_nodelay(nodelay)
  }

  pub fn ttl(&self) -> Result<u32> {
    self.io.source().ttl()
  }

  pub fn set_ttl(&self, ttl: u32) -> Result<()> {
    self.io.source().set_ttl(ttl)
  }

  pub fn linger(&self) -> Result<Option<Duration>> {
    SockRef::from(self).linger()
  }

  pub fn set_linger(&self, linger: Option<Duration>) -> Result<()> {
    SockRef::from(self).set_linger(linger)
  }

  /// Whether data that comes is acknowledged at once. The OS may change it at any time.
  pub fn quickack(&self) -> Result<bool> {
    SockRef::from(self).quickack()
  }

  pub fn set_quickack(&self, quickack: bool) -> Result<()> {
    SockRef::from(self).set_quickack(quickack)
  }

  /// Dropping it then resets the connection, and what was not sent is lost.
  pub fn set_zero_linger(&self) -> Result<()> {
    self.set_linger(Some(Duration::ZERO))
  }
}
