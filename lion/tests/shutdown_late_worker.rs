//! A runtime that shuts down while a worker is still in a long poll, with a socket that moved to it.
#![cfg(target_os = "linux")]

use lion::io::AsyncReadExt;
use lion::net::UnixStream;
use lion::runtime::{Builder, Runtime};
use std::io::{ErrorKind, Read, Write};
use std::os::unix::net::UnixStream as Peer;
use std::sync::mpsc;
use std::time::{Duration, Instant};

const BOUND: Duration = Duration::from_secs(5);

/// `shut_down` must return while the worker is late. The poll goes on with its socket, and the socket is
/// closed after it.
fn shuts_down_beside_a_late_worker(shut_down: impl FnOnce(Runtime)) {
  let runtime = Builder::new_multi_thread().worker_threads(2).enable_all().build().unwrap();
  let (stream, mut peer) = Peer::pair().unwrap();
  let mut stream = runtime.block_on(async { UnixStream::from_std(stream).unwrap() });
  let (is_late, wait_late) = mpsc::channel();
  let (go_on, wait_go_on) = mpsc::channel::<()>();
  let (was_read, wait_read) = mpsc::channel();
  runtime.spawn(async move {
    // It waits, so the socket moves. The first `block_on` is over.
    assert_eq!(stream.read_u8().await.unwrap(), b'a');
    is_late.send(()).unwrap();
    wait_go_on.recv().unwrap();
    was_read.send(stream.read_u8().await.unwrap()).unwrap();
    let _ = stream.read_u8().await;
    panic!("polled after the shutdown");
  });
  std::thread::sleep(Duration::from_millis(20));
  peer.write_all(b"a").unwrap();
  wait_late.recv_timeout(BOUND).expect("the socket got no event from the worker");

  let start = Instant::now();
  shut_down(runtime);
  assert!(start.elapsed() < BOUND, "waited for the late worker");
  peer.set_nonblocking(true).unwrap();
  assert_eq!(peer.read(&mut [0]).unwrap_err().kind(), ErrorKind::WouldBlock, "closed too early");
  peer.set_nonblocking(false).unwrap();

  peer.write_all(b"b").unwrap();
  go_on.send(()).unwrap();
  assert_eq!(wait_read.recv_timeout(BOUND), Ok(b'b'));
  peer.set_read_timeout(Some(BOUND)).unwrap();
  assert_eq!(peer.read(&mut [0]).expect("the late worker did not close its socket"), 0);
}

#[test]
fn shutdown_timeout() {
  shuts_down_beside_a_late_worker(|runtime| runtime.shutdown_timeout(Duration::from_millis(50)));
}

#[test]
fn shutdown_background() {
  shuts_down_beside_a_late_worker(|runtime| runtime.shutdown_background());
}
