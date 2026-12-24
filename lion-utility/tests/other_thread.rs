//! A socket on another thread than that of the runtime it was made in: it cannot wait there, and says so.

use lion_executor::Runtime;
use lion_utility::net::{TcpListener, TcpStream};
use std::future::Future;
use std::io::{ErrorKind, Read, Write};
use std::pin::pin;
use std::sync::mpsc;
use std::task::{Context, Poll, Waker};
use std::thread;
use std::time::Duration;
use tokio::io::{AsyncReadExt, AsyncWriteExt};

/// Runs what `make` returns on a new thread with a runtime of its own. Fails instead of hanging.
fn elsewhere<F: Future<Output: Send + 'static>>(make: impl FnOnce() -> F + Send + 'static) -> F::Output {
  let (tx, rx) = mpsc::channel();
  thread::spawn(move || drop(tx.send(Runtime::new().unwrap().block_on(make()))));
  rx.recv_timeout(Duration::from_secs(20)).expect("hangs or panicked")
}

/// A stream of `rt` and the other side.
fn pair(rt: &Runtime) -> (TcpStream, std::net::TcpStream) {
  let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
  let theirs = std::net::TcpStream::connect(listener.local_addr().unwrap()).unwrap();
  let ours = listener.accept().unwrap().0;
  ours.set_nonblocking(true).unwrap();
  (rt.block_on(async { TcpStream::from_std(ours).unwrap() }), theirs)
}

#[test]
fn a_read_that_would_wait_fails() {
  let rt = Runtime::new().unwrap();
  let (mut ours, mut theirs) = pair(&rt);
  let mut ours = elsewhere(move || async move {
    // The second one finds the socket not ready without asking the OS, if the first left it so.
    for _ in 0..2 {
      let e = ours.read(&mut [0]).await.unwrap_err();
      assert_eq!(e.kind(), ErrorKind::Unsupported);
      assert!(e.to_string().contains("belongs to a runtime on another thread and cannot wait here. Use it"), "{e}");
    }
    ours
  });
  // Back home it works, and has missed nothing.
  theirs.write_all(b"x").unwrap();
  let mut byte = [0];
  assert_eq!(rt.block_on(ours.read(&mut byte)).unwrap(), 1);
  assert_eq!(&byte, b"x");
}

/// On a thread without a runtime.
#[test]
fn an_accept_without_a_runtime_fails() {
  let rt = Runtime::new().unwrap();
  let listener = rt.block_on(TcpListener::bind("127.0.0.1:0")).unwrap();
  let accept = move || pin!(listener.accept()).poll(&mut Context::from_waker(Waker::noop())).map(|r| r.unwrap_err().kind());
  assert_eq!(thread::spawn(accept).join().unwrap(), Poll::Ready(ErrorKind::Unsupported));
}

#[test]
fn a_write_that_would_wait_fails() {
  let rt = Runtime::new().unwrap();
  let (mut ours, mut theirs) = pair(&rt);
  let mut ours = elsewhere(move || async move {
    let e = loop {
      if let Err(e) = ours.write(&[0; 1 << 16]).await { break e }
    };
    assert_eq!(e.kind(), ErrorKind::Unsupported);
    ours
  });
  let reads = thread::spawn(move || while theirs.read(&mut [0; 1 << 16]).unwrap() != 0 {});
  rt.block_on(ours.write_all(&[0; 1 << 20])).unwrap();
  drop(ours);
  reads.join().unwrap();
}

#[test]
fn an_accept_that_would_wait_fails() {
  let rt = Runtime::new().unwrap();
  let listener = rt.block_on(TcpListener::bind("127.0.0.1:0")).unwrap();
  let address = listener.local_addr().unwrap();
  let listener = elsewhere(move || async move {
    assert_eq!(listener.accept().await.unwrap_err().kind(), ErrorKind::Unsupported);
    listener
  });
  let _client = std::net::TcpStream::connect(address).unwrap();
  rt.block_on(listener.accept()).unwrap();
}

/// What need not wait works on any thread.
#[test]
fn a_read_of_what_is_there_works() {
  let rt = Runtime::new().unwrap();
  let (mut ours, mut theirs) = pair(&rt);
  theirs.write_all(b"x").unwrap();
  assert_eq!(elsewhere(move || async move { ours.read(&mut [0]).await.unwrap() }), 1);
}

/// Its own runtime wakes it, on the same thread.
#[test]
fn another_runtime_of_the_same_thread_may_wait() {
  let (first, second) = (Runtime::new().unwrap(), Runtime::new().unwrap());
  let (mut ours, _theirs) = pair(&first);
  second.block_on(async {
    let read = pin!(ours.read(&mut [0])).poll(&mut Context::from_waker(Waker::noop())).map(drop);
    assert!(matches!(read, Poll::Pending));
  });
}
