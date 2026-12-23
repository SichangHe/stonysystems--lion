//! A socket that was made in `block_on`, and is used by a task on a worker when `block_on` is over.

use lion::io::{AsyncReadExt, AsyncWriteExt};
use lion::net::{TcpListener, TcpStream};
use lion::runtime::Builder;
use std::io::{Read, Write};
use std::time::Duration;

async fn echo(mut stream: TcpStream) {
  let mut byte = [0; 1];
  while stream.read_exact(&mut byte).await.is_ok() {
    stream.write_all(&byte).await.unwrap();
  }
}

#[test]
fn a_worker_goes_on_with_a_socket_after_block_on() {
  let runtime = Builder::new_multi_thread().worker_threads(2).enable_all().build().unwrap();
  let listener = runtime.block_on(TcpListener::bind("127.0.0.1:0")).unwrap();
  let mut client = std::net::TcpStream::connect(listener.local_addr().unwrap()).unwrap();
  let (stream, _) = runtime.block_on(listener.accept()).unwrap();
  drop(runtime.spawn(echo(stream)));
  client.set_read_timeout(Some(Duration::from_secs(5))).unwrap();
  for _ in 0..20 {
    // Until the task waits.
    std::thread::sleep(Duration::from_millis(2));
    client.write_all(b"x").unwrap();
    client.read_exact(&mut [0]).expect("the task was not woken");
  }
}

/// Each `block_on` may poll the first reactor while the socket moves away from it, or has.
#[test]
fn many_short_block_on_calls_beside_a_socket_that_moves() {
  let runtime = Builder::new_multi_thread().worker_threads(2).enable_all().build().unwrap();
  let listener = runtime.block_on(TcpListener::bind("127.0.0.1:0")).unwrap();
  let address = listener.local_addr().unwrap();
  for round in 0..100 {
    let client = std::thread::spawn(move || {
      let mut client = std::net::TcpStream::connect(address).unwrap();
      client.set_read_timeout(Some(Duration::from_secs(5))).unwrap();
      for _ in 0..20 {
        client.write_all(b"x").unwrap();
        client.read_exact(&mut [0]).expect("the task was not woken");
      }
    });
    let (stream, _) = runtime.block_on(listener.accept()).unwrap();
    let task = runtime.spawn(echo(stream));
    for _ in 0..round * 10 {
      runtime.block_on(lion::task::yield_now());
    }
    client.join().unwrap();
    runtime.block_on(task).unwrap();
  }
}

/// The reactor that it had there is gone by then.
#[test]
fn a_worker_goes_on_with_a_socket_from_block_on_on_another_thread() {
  let runtime = Builder::new_multi_thread().worker_threads(2).enable_all().build().unwrap();
  let handle = runtime.handle().clone();
  let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
  let address = listener.local_addr().unwrap();
  let stream = std::thread::spawn(move || handle.block_on(TcpStream::connect(address)).unwrap());
  let stream = stream.join().unwrap();
  let mut peer = listener.accept().unwrap().0;
  let task = runtime.spawn(echo(stream));
  peer.set_read_timeout(Some(Duration::from_secs(5))).unwrap();
  for _ in 0..20 {
    std::thread::sleep(Duration::from_millis(2));
    peer.write_all(b"x").unwrap();
    peer.read_exact(&mut [0]).expect("the task was not woken");
  }
  drop(peer);
  runtime.block_on(task).unwrap();
}
