//! `UdpSocket` over the verified `IoKernel`, which `Io` runs.
#![cfg_attr(verus_keep_ghost, verus::trusted)]

use crate::net::addr::{first_ok, resolve, ToSocketAddrs};
use crate::net::datagram::datagram_methods;
use crate::net::options::packet_options;
use crate::net::io::{read_into, readiness_methods, socket_methods, Io, POLLER};
use crate::net::tcp::method::IoMethod;
use bytes::BufMut;
use std::io::{ErrorKind, Result};
use std::net::{Ipv4Addr, Ipv6Addr, SocketAddr};
use std::task::{Context, Poll};
use tokio::io::{Interest, ReadBuf};

pub struct UdpSocket {
  io: Io<mio::net::UdpSocket>,
}

socket_methods!(UdpSocket, mio::net::UdpSocket, std::net::UdpSocket, SocketAddr);
readiness_methods!(UdpSocket);
datagram_methods!(UdpSocket, mio::net::UdpSocket, SocketAddr);
packet_options!(UdpSocket);

fn sender_of_next(socket: &mio::net::UdpSocket) -> Result<SocketAddr> {
  let sender = socket2::SockRef::from(socket).peek_sender()?;
  sender.as_socket().ok_or_else(|| std::io::Error::other("the sender has no IP address"))
}

macro_rules! options {
  ($($get:ident, $set:ident: $T:ty;)*) => {
    impl UdpSocket {$(
      pub fn $get(&self) -> Result<$T> {
        self.io.source().$get()
      }

      pub fn $set(&self, value: $T) -> Result<()> {
        self.io.source().$set(value)
      }
    )*}
  };
}

options! {
  broadcast, set_broadcast: bool;
  ttl, set_ttl: u32;
  multicast_loop_v4, set_multicast_loop_v4: bool;
  multicast_ttl_v4, set_multicast_ttl_v4: u32;
  multicast_loop_v6, set_multicast_loop_v6: bool;
}

impl UdpSocket {
  /// Tries the addresses in turn.
  pub async fn bind<A: ToSocketAddrs>(addr: A) -> Result<UdpSocket> {
    first_ok(addr, async |addr| Self::from_system(mio::net::UdpSocket::bind(addr)?)).await
  }

  /// Sets where `send` sends to and `recv` takes from. Tries the addresses in turn.
  pub async fn connect<A: ToSocketAddrs>(&self, addr: A) -> Result<()> {
    // Not `first_ok`: the compiler finds that a closure which borrows `self` is not `Send` for every lifetime.
    let mut error = std::io::Error::new(ErrorKind::InvalidInput, "could not resolve to any addresses");
    for addr in resolve(addr).await? {
      match self.io.source().connect(addr) {
        Ok(()) => return Ok(()),
        Err(e) => error = e,
      }
    }
    Err(error)
  }

  /// To the first address.
  pub async fn send_to<A: ToSocketAddrs>(&self, buf: &[u8], target: A) -> Result<usize> {
    let Some(&target) = resolve(target).await?.first() else {
      return Err(std::io::Error::new(ErrorKind::InvalidInput, "no addresses to send data to"));
    };
    self.io.run(IoMethod::Write, |socket| socket.send_to(buf, target)).await
  }

  pub fn poll_send_to(&self, cx: &mut Context<'_>, buf: &[u8], target: SocketAddr) -> Poll<Result<usize>> {
    self.io.poll(cx, POLLER, IoMethod::Write, |socket, _| socket.send_to(buf, target))
  }

  pub fn try_send_to(&self, buf: &[u8], target: SocketAddr) -> Result<usize> {
    self.io.try_io(Interest::WRITABLE, |socket| socket.send_to(buf, target))
  }

  /// Reads a message without taking it.
  pub async fn peek(&self, buf: &mut [u8]) -> Result<usize> {
    self.io.run(IoMethod::Read, |socket| socket.peek(buf)).await
  }

  pub fn poll_peek(&self, cx: &mut Context<'_>, buf: &mut ReadBuf<'_>) -> Poll<Result<()>> {
    self.io.poll(cx, POLLER, IoMethod::Read, |socket, _| {
      let n = socket.peek(buf.initialize_unfilled())?;
      buf.advance(n);
      Ok(())
    })
  }

  pub async fn peek_from(&self, buf: &mut [u8]) -> Result<(usize, SocketAddr)> {
    self.io.run(IoMethod::Read, |socket| socket.peek_from(buf)).await
  }

  /// Only the last task that called this or another `poll_recv*` or `poll_peek*` method is woken.
  pub fn poll_peek_from(&self, cx: &mut Context<'_>, buf: &mut ReadBuf<'_>) -> Poll<Result<SocketAddr>> {
    self.io.poll(cx, POLLER, IoMethod::Read, |socket, _| {
      let (n, addr) = socket.peek_from(buf.initialize_unfilled())?;
      buf.advance(n);
      Ok(addr)
    })
  }

  pub fn try_peek(&self, buf: &mut [u8]) -> Result<usize> {
    self.io.try_io(Interest::READABLE, |socket| socket.peek(buf))
  }

  pub fn try_peek_from(&self, buf: &mut [u8]) -> Result<(usize, SocketAddr)> {
    self.io.try_io(Interest::READABLE, |socket| socket.peek_from(buf))
  }

  /// Who sent the next message, which stays there. Others may take it before the caller does.
  pub async fn peek_sender(&self) -> Result<SocketAddr> {
    self.io.run(IoMethod::Read, sender_of_next).await
  }

  /// As `poll_peek_from`.
  pub fn poll_peek_sender(&self, cx: &mut Context<'_>) -> Poll<Result<SocketAddr>> {
    self.io.poll(cx, POLLER, IoMethod::Read, |socket, _| sender_of_next(socket))
  }

  pub fn try_peek_sender(&self) -> Result<SocketAddr> {
    self.io.try_io(Interest::READABLE, sender_of_next)
  }

  pub fn join_multicast_v4(&self, group: Ipv4Addr, interface: Ipv4Addr) -> Result<()> {
    self.io.source().join_multicast_v4(&group, &interface)
  }

  pub fn leave_multicast_v4(&self, group: Ipv4Addr, interface: Ipv4Addr) -> Result<()> {
    self.io.source().leave_multicast_v4(&group, &interface)
  }

  pub fn join_multicast_v6(&self, group: &Ipv6Addr, interface: u32) -> Result<()> {
    self.io.source().join_multicast_v6(group, interface)
  }

  pub fn leave_multicast_v6(&self, group: &Ipv6Addr, interface: u32) -> Result<()> {
    self.io.source().leave_multicast_v6(group, interface)
  }
}
