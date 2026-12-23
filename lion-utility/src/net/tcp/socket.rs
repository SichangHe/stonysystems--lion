// Trusted glue: TcpSocket is a socket2-based builder (SO_REUSEADDR/REUSEPORT for
// the multi-thread / Tokio-Partition style benchmarks). It performs no reactor
// registration itself — that happens when it converts to a TcpListener (listen)
// or TcpStream (connect), both of which carry a verified IoKernel. Plain Rust /
// `verus::trusted`.
#![cfg_attr(verus_keep_ghost, verus::trusted)]

use crate::net::options::packet_options;
use crate::net::tcp::listener::TcpListener;
use crate::net::tcp::stream::TcpStream;
use socket2::{Domain, Protocol, Socket, Type};
use std::io::Result;
use std::net::SocketAddr;
use std::time::Duration;
use std::os::unix::io::{AsFd, AsRawFd, BorrowedFd, FromRawFd, IntoRawFd, RawFd};

#[derive(Debug)]
pub struct TcpSocket {
  inner: Socket,
}

packet_options!(TcpSocket);

macro_rules! options {
  ($($get:ident = $system_get:ident -> $Got:ty, $set:ident = $system_set:ident($Set:ty);)*) => {
    impl TcpSocket {$(
      pub fn $get(&self) -> Result<$Got> {
        self.inner.$system_get()?.try_into().map_err(std::io::Error::other)
      }

      pub fn $set(&self, value: $Set) -> Result<()> {
        self.inner.$system_set(value.try_into().map_err(std::io::Error::other)?)
      }
    )*}
  };
}

options! {
  keepalive = keepalive -> bool, set_keepalive = set_keepalive(bool);
  reuseaddr = reuse_address -> bool, set_reuseaddr = set_reuse_address(bool);
  reuseport = reuse_port -> bool, set_reuseport = set_reuse_port(bool);
  nodelay = nodelay -> bool, set_nodelay = set_nodelay(bool);
  send_buffer_size = send_buffer_size -> u32, set_send_buffer_size = set_send_buffer_size(u32);
  recv_buffer_size = recv_buffer_size -> u32, set_recv_buffer_size = set_recv_buffer_size(u32);
}

impl TcpSocket {
  pub fn linger(&self) -> Result<Option<Duration>> {
    self.inner.linger()
  }

  pub fn set_linger(&self, linger: Option<Duration>) -> Result<()> {
    self.inner.set_linger(linger)
  }

  /// Dropping the stream then resets the connection, and what was not sent is lost.
  pub fn set_zero_linger(&self) -> Result<()> {
    self.set_linger(Some(Duration::ZERO))
  }

  pub fn take_error(&self) -> Result<Option<std::io::Error>> {
    self.inner.take_error()
  }

  pub fn new_v4() -> Result<TcpSocket> {
    let inner = Socket::new(Domain::IPV4, Type::STREAM, Some(Protocol::TCP))?;
    inner.set_nonblocking(true)?;
    Ok(TcpSocket { inner })
  }

  pub fn new_v6() -> Result<TcpSocket> {
    let inner = Socket::new(Domain::IPV6, Type::STREAM, Some(Protocol::TCP))?;
    inner.set_nonblocking(true)?;
    Ok(TcpSocket { inner })
  }

  pub fn bind(&self, addr: SocketAddr) -> Result<()> {
    self.inner.bind(&addr.into())
  }

  pub fn listen(self, backlog: u32) -> Result<TcpListener> {
    self.inner.listen(backlog as i32)?;
    let std_listener: std::net::TcpListener = self.inner.into();
    TcpListener::from_std(std_listener)
  }

  pub fn local_addr(&self) -> Result<SocketAddr> {
    self.inner.local_addr().and_then(|addr| {
      addr.as_socket().ok_or_else(|| {
        std::io::Error::new(std::io::ErrorKind::Other, "not a socket address")
      })
    })
  }

  pub async fn connect(self, addr: SocketAddr) -> Result<TcpStream> {
    match self.inner.connect(&addr.into()) {
      Ok(()) => {}
      Err(ref e) if e.raw_os_error() == Some(36) => {}   // EINPROGRESS (macOS)
      Err(ref e) if e.raw_os_error() == Some(115) => {}  // EINPROGRESS (Linux)
      Err(ref e) if e.kind() == std::io::ErrorKind::WouldBlock => {}
      Err(e) => return Err(e),
    }
    let std_stream: std::net::TcpStream = self.inner.into();
    let mio_stream = mio::net::TcpStream::from_std(std_stream);
    TcpStream::connected(mio_stream).await
  }

  pub fn from_std_stream(stream: std::net::TcpStream) -> TcpSocket {
    let raw_fd = stream.into_raw_fd();
    let socket = unsafe { Socket::from_raw_fd(raw_fd) };
    TcpSocket { inner: socket }
  }
}

impl AsRawFd for TcpSocket {
  fn as_raw_fd(&self) -> RawFd {
    self.inner.as_raw_fd()
  }
}

impl AsFd for TcpSocket {
  fn as_fd(&self) -> BorrowedFd<'_> {
    unsafe { BorrowedFd::borrow_raw(self.inner.as_raw_fd()) }
  }
}
