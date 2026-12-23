//! Attacks on sockets that move to a worker's reactor, and on panics that wait for a park's end.
#![cfg(target_os = "linux")]

use lion::io::{AsyncReadExt, AsyncWriteExt};
use lion::net::{UnixListener, UnixStream};
use lion::runtime::{Builder, Runtime};
use lion::time::{sleep, timeout};
use std::future::Future;
use std::io::{ErrorKind, Read, Write};
use std::os::fd::{AsRawFd, RawFd};
use std::os::unix::net::UnixStream as Peer;
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::sync::atomic::{AtomicBool, Ordering::SeqCst};
use std::sync::{mpsc, Arc, Barrier, Mutex};
use std::task::{Context, Wake, Waker};
use std::time::Duration;

const BOUND: Duration = Duration::from_secs(5);

fn many(n_workers: usize) -> Runtime {
  Builder::new_multi_thread().worker_threads(n_workers).enable_all().build().unwrap()
}

fn one() -> Runtime {
  Builder::new_current_thread().enable_all().build().unwrap()
}

/// Not TCP: many runs would use up the machine's ports.
fn pair(home: &Runtime) -> (UnixStream, Peer) {
  let (stream, peer) = Peer::pair().unwrap();
  peer.set_read_timeout(Some(BOUND)).unwrap();
  (home.block_on(async { UnixStream::from_std(stream).unwrap() }), peer)
}

/// How many epoll instances of this process have `fd`. Each has two descriptors: Lion keeps a copy.
fn n_epolls_with(fd: RawFd) -> usize {
  let entry = format!("tfd:{fd:>9} ");
  let infos = std::fs::read_dir("/proc/self/fdinfo").unwrap();
  infos.filter(|f| std::fs::read_to_string(f.as_ref().unwrap().path()).is_ok_and(|s| s.contains(&entry))).count() / 2
}

/// The runtime that made the socket polls all the time. A second one uses the socket for a while.
#[test]
fn a_socket_works_after_a_second_runtime_that_used_it_is_gone() {
  let home = one();
  let (mut stream, mut peer) = pair(&home);
  let read = home.block_on(async {
    let writer = std::thread::spawn(move || {
      for byte in 0..2 {
        std::thread::sleep(Duration::from_millis(100));
        peer.write_all(&[byte]).unwrap();
      }
      peer
    });
    let used = lion::task::spawn_blocking(move || {
      let other = many(2);
      let task = other.spawn(async move {
        assert_eq!(stream.read_u8().await.unwrap(), 0);
        stream
      });
      other.block_on(task).unwrap()
    });
    stream = timeout(BOUND, used).await.expect("the first event was lost").unwrap();
    let read = timeout(BOUND, stream.read_u8()).await;
    writer.join().unwrap();
    read
  });
  assert_eq!(read.expect("the second event was lost").unwrap(), 1);
}

struct OnWake<F>(F);

impl<F: Fn() + Send + Sync> Wake for OnWake<F> {
  fn wake(self: Arc<Self>) {
    (self.0)()
  }
}

/// One waker panics. Another one of the same park runs a runtime of its own, which has no part in it.
#[test]
fn a_nested_park_does_not_take_the_outer_parks_panic() {
  let inner = Arc::new(Mutex::new(Vec::new()));
  let log = inner.clone();
  let panics = Waker::from(Arc::new(OnWake(|| panic!("the first waker"))));
  let nests = Waker::from(Arc::new(OnWake(move || {
    let nested = catch_unwind(|| one().block_on(sleep(Duration::from_millis(1))));
    log.lock().unwrap().push(nested.is_ok());
  })));
  let outer = catch_unwind(AssertUnwindSafe(|| {
    one().block_on(async {
      let mut timers = [&nests, &panics, &nests].map(|_| Box::pin(sleep(Duration::from_millis(5))));
      for (timer, waker) in timers.iter_mut().zip([&nests, &panics, &nests]) {
        assert!(timer.as_mut().poll(&mut Context::from_waker(waker)).is_pending());
      }
      std::thread::sleep(Duration::from_millis(10));
      sleep(Duration::from_millis(50)).await;
    })
  }));
  assert!(inner.lock().unwrap().iter().all(|ok| *ok), "a nested `block_on` got the outer park's panic");
  let message = *outer.expect_err("the outer `block_on` got no panic").downcast::<&str>().unwrap();
  assert_eq!(message, "the first waker");
}

/// The worker's reads are cancelled again and again, while `block_on` waits for the same socket for
/// short times. Each byte must be answered by one of them.
#[test]
fn cancelled_waits_on_both_sides_of_a_move() {
  let runtime = many(2);
  for round in 0..150u64 {
    let (stream, mut peer) = pair(&runtime);
    let stream = Arc::new(stream);
    let is_over = Arc::new(AtomicBool::new(false));
    let answer = |stream: &UnixStream| match stream.try_read(&mut [0; 8]) {
      Ok(0) => {}
      Ok(n) => assert_eq!(stream.try_write(&[1; 8][..n]).unwrap(), n),
      Err(e) => assert_eq!(e.kind(), ErrorKind::WouldBlock),
    };
    let tasks = [0, 1].map(|i| {
      let (stream, is_over) = (stream.clone(), is_over.clone());
      runtime.spawn(async move {
        let mut n = round + i;
        while !is_over.load(SeqCst) {
          n = n * 31 % 1009;
          lion::select! {
            r = stream.readable() => { r.unwrap(); answer(&stream) }
            _ = sleep(Duration::from_millis(n % 4)) => {}
          }
        }
      })
    });
    let client = std::thread::spawn(move || {
      for i in 0..20 {
        std::thread::sleep(Duration::from_micros((round * 7 + i * 13) % 200));
        peer.write_all(b"x").unwrap();
        peer.read_exact(&mut [0]).expect("an event was lost");
      }
      peer
    });
    while !client.is_finished() {
      runtime.block_on(async {
        if timeout(Duration::from_millis(1), stream.readable()).await.is_ok() {
          answer(&stream);
        }
      });
    }
    let _peer = client.join().unwrap();
    is_over.store(true, SeqCst);
    for task in tasks {
      runtime.block_on(task).unwrap();
    }
    assert_eq!(n_epolls_with(stream.as_raw_fd()), 1);
  }
}

/// The first reactor, of a `Handle::block_on`, goes away on its thread while a worker takes over its
/// sockets.
#[test]
fn the_first_runtime_is_dropped_during_the_moves() {
  const N: usize = 8;
  let workers = many(2);
  for round in 0..200 {
    let barrier = Arc::new(Barrier::new(2));
    let (send, receive) = mpsc::channel();
    let dropper = std::thread::spawn({
      let (barrier, handle) = (barrier.clone(), workers.handle().clone());
      move || {
        handle.block_on(async {
          for _ in 0..N {
            let (stream, peer) = Peer::pair().unwrap();
            peer.set_read_timeout(Some(BOUND)).unwrap();
            send.send((UnixStream::from_std(stream).unwrap(), peer)).unwrap();
          }
          drop(send);
          barrier.wait();
          for _ in 0..round * 97 % 20_000 {
            std::hint::spin_loop();
          }
        })
      }
    });
    let (streams, peers): (Vec<_>, Vec<_>) = receive.iter().unzip();
    barrier.wait();
    let tasks: Vec<_> = streams
      .into_iter()
      .map(|mut stream| {
        workers.spawn(async move {
          while let Ok(byte) = stream.read_u8().await {
            stream.write_all(&[byte]).await.unwrap();
          }
        })
      })
      .collect();
    for mut peer in &peers {
      peer.write_all(b"x").unwrap();
    }
    for mut peer in &peers {
      peer.read_exact(&mut [0]).expect("an event was lost");
    }
    dropper.join().unwrap();
    for mut peer in peers {
      peer.write_all(b"x").unwrap();
      peer.read_exact(&mut [0]).expect("an event was lost");
    }
    for task in tasks {
      workers.block_on(async { timeout(BOUND, task).await.expect("the end was lost").unwrap() });
    }
  }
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

/// Pipes move too. The last one goes back to `block_on` and then out of Lion.
#[test]
fn the_pipes_of_a_process_move() {
  let runtime = many(2);
  let mut child = runtime.block_on(async {
    let mut command = lion::process::Command::new("cat");
    command.stdin(std::process::Stdio::piped()).stdout(std::process::Stdio::piped()).spawn().unwrap()
  });
  let (mut stdin, mut stdout) = (child.stdin.take().unwrap(), child.stdout.take().unwrap());
  let (fd_out, (send, receive)) = (stdout.as_raw_fd(), mpsc::channel());
  let reader = runtime.spawn(async move {
    let mut data = [0; 4];
    while stdout.read_exact(&mut data).await.is_ok() {
      send.send(data).unwrap();
    }
  });
  std::thread::sleep(Duration::from_millis(20));
  assert_eq!(n_epolls_with(fd_out), 1);
  let writer = runtime.spawn(async move {
    for i in 0..50 {
      stdin.write_all(&[i; 4]).await.unwrap();
      sleep(Duration::from_millis(1)).await;
    }
  });
  for i in 0..50 {
    assert_eq!(receive.recv_timeout(BOUND).expect("an event was lost"), [i; 4]);
  }
  runtime.block_on(async {
    timeout(BOUND, writer).await.unwrap().unwrap();
    timeout(BOUND, reader).await.expect("the end was lost").unwrap();
    assert!(timeout(BOUND, child.wait()).await.expect("the exit was lost").unwrap().success());
  });
}

/// Leaves Lion after a move, and is registered with the first reactor again.
#[test]
fn a_moved_listener_leaves_and_comes_back() {
  let runtime = many(2);
  let path = std::env::temp_dir().join(format!("lion-moves-{}", std::process::id()));
  let mut listener = runtime.block_on(async { UnixListener::bind(&path).unwrap() });
  for _ in 0..50 {
    let task = runtime.spawn(async move { (listener.accept().await.unwrap().0, listener) });
    std::thread::sleep(Duration::from_millis(1));
    let mut client = Peer::connect(&path).unwrap();
    let (stream, moved) = runtime.block_on(async { timeout(BOUND, task).await.expect("lost").unwrap() });
    let std_listener = moved.into_std().unwrap();
    assert_eq!(n_epolls_with(std_listener.as_raw_fd()), 0);
    // The same number, with the first reactor again.
    listener = runtime.block_on(async { UnixListener::from_std(std_listener).unwrap() });
    drop(stream);
    assert_eq!(client.read(&mut [0]).unwrap(), 0);
  }
  std::fs::remove_file(path).unwrap();
}

/// A task on the worker reads the first byte, and `block_on` the second one. Meanwhile another task blocks
/// the worker, in the way that is allowed, until `block_on` has read.
#[test]
#[ignore = "an accepted limit: a socket lives on one worker, which delivers nothing while a task blocks it"]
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
