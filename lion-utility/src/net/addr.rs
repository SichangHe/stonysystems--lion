//! Socket addresses from the types that Tokio takes. Names are looked up on a blocking thread.
#![cfg_attr(verus_keep_ghost, verus::trusted)]

use lion_executor::spawn_blocking;
use std::io::{Error, Result};
use std::net::{IpAddr, Ipv4Addr, Ipv6Addr, SocketAddr, SocketAddrV4, SocketAddrV6};

pub trait ToSocketAddrs {
  /// The addresses, or else the `name:port` to look up.
  fn known_addrs(&self) -> std::result::Result<Vec<SocketAddr>, String>;
}

/// Finds the addresses of a host, as `name:port` or `(name, port)`.
pub async fn lookup_host(host: impl ToSocketAddrs) -> Result<impl Iterator<Item = SocketAddr>> {
  resolve(host).await.map(Vec::into_iter)
}

pub(crate) async fn resolve(addr: impl ToSocketAddrs) -> Result<Vec<SocketAddr>> {
  match addr.known_addrs() {
    Ok(addrs) => Ok(addrs),
    Err(name) => spawn_blocking(move || std::net::ToSocketAddrs::to_socket_addrs(&name).map(Iterator::collect))
      .await
      .map_err(Error::other)?,
  }
}

macro_rules! one_address {
  ($($t:ty),*) => {$(
    impl ToSocketAddrs for $t {
      fn known_addrs(&self) -> std::result::Result<Vec<SocketAddr>, String> {
        Ok(vec![SocketAddr::from(*self)])
      }
    }
  )*};
}

one_address!(SocketAddr, SocketAddrV4, SocketAddrV6, (IpAddr, u16), (Ipv4Addr, u16), (Ipv6Addr, u16));

impl ToSocketAddrs for [SocketAddr] {
  fn known_addrs(&self) -> std::result::Result<Vec<SocketAddr>, String> {
    Ok(self.to_vec())
  }
}

impl ToSocketAddrs for str {
  fn known_addrs(&self) -> std::result::Result<Vec<SocketAddr>, String> {
    self.parse().map(|addr| vec![addr]).map_err(|_| self.to_owned())
  }
}

impl ToSocketAddrs for String {
  fn known_addrs(&self) -> std::result::Result<Vec<SocketAddr>, String> {
    self.as_str().known_addrs()
  }
}

impl ToSocketAddrs for (&str, u16) {
  fn known_addrs(&self) -> std::result::Result<Vec<SocketAddr>, String> {
    let (host, port) = *self;
    host.parse::<IpAddr>().map(|ip| vec![(ip, port).into()]).map_err(|_| format!("{host}:{port}"))
  }
}

impl ToSocketAddrs for (String, u16) {
  fn known_addrs(&self) -> std::result::Result<Vec<SocketAddr>, String> {
    (self.0.as_str(), self.1).known_addrs()
  }
}

impl<T: ToSocketAddrs + ?Sized> ToSocketAddrs for &T {
  fn known_addrs(&self) -> std::result::Result<Vec<SocketAddr>, String> {
    (**self).known_addrs()
  }
}

/// Tries the addresses in turn. The error is the last one's.
pub(crate) async fn first_ok<T>(
  addr: impl ToSocketAddrs,
  mut attempt: impl AsyncFnMut(SocketAddr) -> Result<T>,
) -> Result<T> {
  let mut error = Error::new(std::io::ErrorKind::InvalidInput, "could not resolve to any addresses");
  for addr in resolve(addr).await? {
    match attempt(addr).await {
      Ok(value) => return Ok(value),
      Err(e) => error = e,
    }
  }
  Err(error)
}
