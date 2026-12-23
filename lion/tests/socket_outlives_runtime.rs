//! Sockets that are used when their own runtime is gone.

use lion::io::unix::AsyncFd;
use lion::io::{AsyncReadExt, AsyncWriteExt, Interest};
use lion::net::{UnixDatagram, UnixListener, UnixStream};
use lion::runtime::{Builder, Runtime};
use lion::time::timeout;
use std::future::Future;
use std::io::Result;
use std::sync::mpsc;
use std::thread;
use std::time::Duration;

const BOUND: Duration = Duration::from_secs(10);

fn one() -> Runtime {
  Builder::new_current_thread().enable_all().build().unwrap()
}

fn many() -> Runtime {
  Builder::new_multi_thread().worker_threads(1).enable_all().build().unwrap()
}

/// In a runtime that has ended.
fn made<T>(make: impl FnOnce() -> Result<T>) -> T {
  one().block_on(async { make() }).unwrap()
}

async fn fails<T: std::fmt::Debug>(wait: impl Future<Output = Result<T>>) {
  let error = timeout(BOUND, wait).await.expect("it waits for ever").unwrap_err();
  assert!(error.to_string().starts_with("the runtime of this socket has ended"), "{error}");
}

#[test]
#[cfg_attr(miri, ignore = "Miri knows no datagram sockets")]
fn who_would_wait_gets_an_error() {
  let (mut stream, _peer) = made(UnixStream::pair);
  let (datagram, _other) = made(UnixDatagram::pair);
  let fd = made(|| AsyncFd::with_interest(std::os::unix::net::UnixStream::pair()?.0, Interest::READABLE));
  let path = std::env::temp_dir().join(format!("lion_outlives_{}", std::process::id()));
  let listener = made(|| UnixListener::bind(&path));
  std::fs::remove_file(path).unwrap();
  one().block_on(async {
    for _ in 0..2 {
      fails(stream.read_u8()).await;
    }
    fails(stream.write_all(&[0; 10_000_000])).await;
    fails(stream.readable()).await;
    fails(datagram.recv(&mut [0])).await;
    fails(listener.accept()).await;
    fails(fd.async_io(Interest::READABLE, |_| Err::<(), _>(std::io::ErrorKind::WouldBlock.into()))).await;
  });
}

/// Unlike Tokio's.
#[test]
fn what_need_not_wait_still_works() {
  let (mut stream, mut peer) = made(UnixStream::pair);
  one().block_on(async {
    stream.write_all(b"ab").await.unwrap();
    assert_eq!(peer.read_u8().await.unwrap(), b'a');
    assert_eq!(peer.read_u8().await.unwrap(), b'b');
    fails(peer.read_u8()).await;
  });
}

/// The runtime ends before, while or after another thread starts to wait.
#[test]
fn who_waits_on_another_thread_is_woken() {
  for round in 0..if cfg!(miri) { 5 } else { 2000 } {
    let home = one();
    let (mut stream, _peer) = home.block_on(async { UnixStream::pair().unwrap() });
    let (send, ready) = mpsc::channel();
    let waiter = thread::spawn(move || {
      let runtime = one();
      send.send(()).unwrap();
      runtime.block_on(fails(stream.read_u8()));
    });
    ready.recv().unwrap();
    for _ in 0..round * 20 {
      std::hint::spin_loop();
    }
    drop(home);
    waiter.join().unwrap();
  }
}

/// The reactor of `Handle::block_on` ends with that call, but the runtime goes on, and a worker takes over.
#[test]
fn a_worker_takes_the_socket_over() {
  let runtime = many();
  let handle = runtime.handle().clone();
  let pair = thread::spawn(move || handle.block_on(async { UnixStream::pair().unwrap() }));
  let (mut stream, mut peer) = pair.join().unwrap();
  let reader = runtime.spawn(async move {
    let read = stream.read_u8().await;
    (stream, read)
  });
  thread::sleep(Duration::from_millis(20));
  one().block_on(peer.write_all(b"a")).unwrap();
  let (mut stream, read) = runtime.block_on(async { timeout(BOUND, reader).await }).unwrap().unwrap();
  assert_eq!(read.unwrap(), b'a');
  drop(runtime);
  one().block_on(fails(stream.read_u8()));
}
