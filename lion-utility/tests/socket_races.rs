//! Sockets and stream halves that two threads use at once. Under Miri, a data race here is an error.

use lion_executor::Runtime;
use lion_utility::net::{TcpListener, TcpStream, UdpSocket};
use std::future::Future;
use std::pin::pin;
use std::sync::Arc;
use std::task::{Context, Poll, Waker};
use std::thread;
use tokio::io::{AsyncReadExt, AsyncWriteExt};

const N_POLLS: usize = if cfg!(miri) { 5 } else { 1000 };

/// Polls new futures, which wait or are ready, on a thread with a runtime of its own.
fn poll_many<F: Future>(new: impl Fn() -> F) {
  Runtime::new().unwrap().block_on(async {
    for _ in 0..N_POLLS {
      let _: Poll<_> = pin!(new()).poll(&mut Context::from_waker(Waker::noop()));
    }
  });
}

#[test]
#[cfg_attr(miri, ignore = "Miri has no UDP")]
fn threads_share_a_udp_socket() {
  let rt = Runtime::new().unwrap();
  let socket = rt.block_on(UdpSocket::bind("127.0.0.1:0")).unwrap();
  let address = socket.local_addr().unwrap();
  thread::scope(|s| {
    s.spawn(|| poll_many(|| async { socket.recv_from(&mut [0]).await.map(drop) }));
    s.spawn(|| poll_many(|| socket.send_to(b"x", address)));
  });
}

#[test]
fn threads_share_a_listener() {
  let rt = Runtime::new().unwrap();
  let listener = Arc::new(rt.block_on(TcpListener::bind("127.0.0.1:0")).unwrap());
  thread::scope(|s| {
    for _ in 0..2 {
      s.spawn(|| poll_many(|| listener.accept()));
    }
  });
}

#[test]
fn threads_have_a_half_of_a_stream_each() {
  let rt = Runtime::new().unwrap();
  let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
  let ours = std::net::TcpStream::connect(listener.local_addr().unwrap()).unwrap();
  let _theirs = listener.accept().unwrap();
  let (mut read, mut write) = rt.block_on(async { TcpStream::from_std(ours).unwrap() }).into_split();
  thread::scope(|s| {
    s.spawn(move || {
      Runtime::new().unwrap().block_on(async {
        for _ in 0..N_POLLS {
          let _: Poll<_> = pin!(read.read(&mut [0])).poll(&mut Context::from_waker(Waker::noop()));
        }
      })
    });
    s.spawn(move || {
      Runtime::new().unwrap().block_on(async {
        for _ in 0..N_POLLS {
          let _: Poll<_> = pin!(write.write(b"x")).poll(&mut Context::from_waker(Waker::noop()));
        }
      })
    });
  });
}
