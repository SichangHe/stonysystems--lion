//! More attacks on sockets that move to a worker's reactor.
#![cfg(target_os = "linux")]

use lion::io::{AsyncReadExt, AsyncWriteExt};
use lion::net::UnixStream;
use lion::runtime::{Builder, Runtime};
use lion::time::{sleep, timeout};
use std::io::{Read, Write};
use std::os::unix::net::UnixStream as Peer;
use std::sync::mpsc;
use std::time::Duration;

const BOUND: Duration = Duration::from_secs(5);

fn many(n: usize) -> Runtime {
  Builder::new_multi_thread().worker_threads(n).enable_all().build().unwrap()
}

/// A task on the worker reads the first byte, and `block_on` the second one. Meanwhile another task blocks
/// the worker, in the way that is allowed, until `block_on` has read.
#[test]
fn block_on_reads_from_a_socket_that_a_worker_used_while_another_task_blocks_that_worker() {
  let runtime = many(1);
  let (stream, mut peer) = Peer::pair().unwrap();
  let mut stream = runtime.block_on(async { UnixStream::from_std(stream).unwrap() });
  let task = runtime.spawn(async move {
    assert_eq!(stream.read_u8().await.unwrap(), 1);
    stream
  });
  std::thread::sleep(Duration::from_millis(20));
  peer.write_all(&[1]).unwrap();
  let mut stream = runtime.block_on(task).unwrap();
  let (answer, question) = mpsc::channel();
  let blocked = runtime.spawn(async move { lion::task::block_in_place(|| question.recv_timeout(2 * BOUND)) });
  let writer = std::thread::spawn(move || {
    std::thread::sleep(Duration::from_millis(50));
    peer.write_all(&[2]).unwrap();
    peer
  });
  let read = runtime.block_on(async { timeout(BOUND, stream.read_u8()).await });
  let _peer = writer.join().unwrap();
  answer.send(()).unwrap();
  runtime.block_on(blocked).unwrap().unwrap();
  assert_eq!(read.expect("no event while the worker is blocked").unwrap(), 2);
}

/// As `the_first_runtime_is_dropped_during_the_moves`, but the first reactor is also polled during them, so
/// that it has events in hand.
#[test]
fn the_first_reactor_is_polled_and_dropped_during_the_moves() {
  const N: usize = 8;
  let workers = many(2);
  for round in 0..200u64 {
    let (send, receive) = mpsc::channel();
    let handle = workers.handle().clone();
    let first = std::thread::spawn(move || {
      handle.block_on(async {
        for _ in 0..N {
          let (stream, peer) = Peer::pair().unwrap();
          peer.set_read_timeout(Some(BOUND)).unwrap();
          send.send((UnixStream::from_std(stream).unwrap(), peer)).unwrap();
        }
        drop(send);
        for _ in 0..round % 40 {
          lion::task::yield_now().await;
        }
        if round % 3 == 0 {
          sleep(Duration::from_millis(1)).await;
        }
      })
    });
    let mut tasks = Vec::new();
    let mut peers = Vec::new();
    for (mut stream, mut peer) in receive {
      tasks.push(workers.spawn(async move {
        while let Ok(byte) = stream.read_u8().await {
          stream.write_all(&[byte]).await.unwrap();
        }
      }));
      peer.write_all(b"x").unwrap();
      peers.push(peer);
    }
    for mut peer in &peers {
      peer.read_exact(&mut [0]).expect("an event was lost");
      peer.write_all(b"x").unwrap();
    }
    first.join().unwrap();
    for mut peer in peers {
      peer.read_exact(&mut [0]).expect("an event was lost");
    }
    for task in tasks {
      workers.block_on(async { timeout(BOUND, task).await.expect("the end was lost").unwrap() });
    }
  }
}
