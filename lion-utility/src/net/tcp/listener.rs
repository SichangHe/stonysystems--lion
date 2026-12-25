//! `TcpListener` over the verified `IoKernel`, which `Io` runs.
#![cfg_attr(verus_keep_ghost, verus::trusted)]

use crate::net::addr::{first_ok, ToSocketAddrs};
use crate::net::io::{socket_methods, Io, POLLER};
use crate::net::tcp::method::IoMethod;
use crate::net::tcp::stream::TcpStream;
use std::io::Result;
use std::net::SocketAddr;
use std::task::{ready, Context, Poll};

pub struct TcpListener {
  io: Io<mio::net::TcpListener>,
}

socket_methods!(TcpListener, mio::net::TcpListener, std::net::TcpListener, SocketAddr);

impl TcpListener {
  /// Tries the addresses in turn.
  pub async fn bind<A: ToSocketAddrs>(addr: A) -> Result<TcpListener> {
    first_ok(addr, async |addr| Self::from_system(mio::net::TcpListener::bind(addr)?)).await
  }

  /// Any number of tasks may accept. Cancel safe.
  pub async fn accept(&self) -> Result<(TcpStream, SocketAddr)> {
    let (stream, addr) = self.io.run(IoMethod::Accept, |listener| listener.accept()).await?;
    Ok((TcpStream::from_system(stream)?, addr))
  }

  /// Only the last task that called this is woken.
  pub fn poll_accept(&self, cx: &mut Context<'_>) -> Poll<Result<(TcpStream, SocketAddr)>> {
    let (stream, addr) = ready!(self.io.poll(cx, POLLER, IoMethod::Accept, |listener, _| listener.accept()))?;
    Poll::Ready(TcpStream::from_system(stream).map(|stream| (stream, addr)))
  }

  pub fn ttl(&self) -> Result<u32> {
    self.io.source().ttl()
  }

  pub fn set_ttl(&self, ttl: u32) -> Result<()> {
    self.io.source().set_ttl(ttl)
  }
}
