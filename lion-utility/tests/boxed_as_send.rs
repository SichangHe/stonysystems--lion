//! Programs box these futures as `dyn Future + Send`. This only has to compile.

use lion_utility::net::{TcpListener, TcpStream, UdpSocket};
use std::future::Future;
use std::net::SocketAddr;

fn _is_send(_: impl Future + Send) {}

#[test]
fn futures_of_sockets_can_be_boxed_as_send() {
  fn _udp<'a>(socket: &'a UdpSocket, addr: SocketAddr, buf: &'a mut [u8]) {
    _is_send(UdpSocket::bind(addr));
    _is_send(socket.connect(addr));
    _is_send(socket.send_to(b"x", addr));
    _is_send(socket.recv_from(buf));
  }
  fn _tcp(listener: &TcpListener, addr: SocketAddr) {
    _is_send(TcpListener::bind(addr));
    _is_send(TcpStream::connect(addr));
    _is_send(listener.accept());
  }
}
