//! Which reactor and clock `Handle::block_on` takes: other runtimes in between, runtimes that ended
//! (authored by agents).
#![cfg(target_os = "linux")]

use lion::io::{AsyncReadExt, AsyncWriteExt};
use lion::net::UnixStream;
use lion::runtime::{Builder, Handle, Runtime};
use lion::task::block_in_place;
use lion::time::{sleep, timeout, Instant as LionInstant};
use std::os::unix::net::UnixStream as Peer;
use std::sync::mpsc;
use std::thread;
use std::time::{Duration, Instant};

const BOUND: Duration = Duration::from_secs(5);
const HOUR: Duration = Duration::from_secs(3600);
const MS: Duration = Duration::from_millis(1);

fn many() -> Runtime {
  Builder::new_multi_thread().worker_threads(2).enable_all().build().unwrap()
}

fn one() -> Runtime {
  Builder::new_current_thread().enable_all().build().unwrap()
}

fn paused() -> Runtime {
  Builder::new_current_thread().enable_all().start_paused(true).build().unwrap()
}

/// A new socket gets an event that comes only while it is waited for, and a timer ends.
async fn works() {
  let (stream, mut peer) = Peer::pair().unwrap();
  let mut stream = UnixStream::from_std(stream).unwrap();
  let writer = thread::spawn(move || {
    thread::sleep(5 * MS);
    std::io::Write::write_all(&mut peer, b"a").unwrap();
    peer
  });
  assert_eq!(stream.read_u8().await.unwrap(), b'a');
  stream.write_all(b"b").await.unwrap();
  sleep(MS).await;
  drop(writer.join().unwrap());
}

/// The paused clock jumps, and only for who has it.
async fn jumps() {
  let (real, start) = (Instant::now(), LionInstant::now());
  sleep(HOUR).await;
  assert!(start.elapsed() >= HOUR && real.elapsed() < BOUND);
}

async fn does_not_jump() {
  let real = Instant::now();
  sleep(20 * MS).await;
  assert!(real.elapsed() >= 20 * MS, "the other runtime's clock");
  assert!(timeout(20 * MS, sleep(HOUR)).await.is_err());
}

fn bounded(f: impl FnOnce() + Send + 'static) {
  let (send, done) = mpsc::channel();
  let thread = thread::spawn(move || {
    f();
    send.send(()).unwrap();
  });
  if done.recv_timeout(3 * BOUND) == Err(mpsc::RecvTimeoutError::Timeout) {
    panic!("it hangs");
  }
  thread.join().unwrap();
}

/// On the thread that made both.
#[test]
fn a_paused_runtime_and_another_at_home() {
  bounded(|| {
    let (a, b) = (paused(), one());
    let (ha, hb) = (a.handle().clone(), b.handle().clone());
    a.block_on(async {
      jumps().await;
      hb.block_on(async {
        does_not_jump().await;
        works().await;
        ha.block_on(jumps());
        does_not_jump().await;
      });
      jumps().await;
    });
    b.block_on(async {
      ha.block_on(async {
        jumps().await;
        hb.block_on(does_not_jump());
        jumps().await;
      });
      does_not_jump().await;
      works().await;
    });
  });
}

#[test]
fn a_paused_runtime_and_another_on_a_plain_thread() {
  bounded(|| {
    let (a, b, c) = (paused(), one(), many());
    let (ha, hb, hc) = (a.handle().clone(), b.handle().clone(), c.handle().clone());
    thread::spawn(move || {
      ha.block_on(async {
        jumps().await;
        // The second level shares the reactor of the first.
        ha.block_on(jumps());
        for other in [&hb, &hc] {
          other.block_on(async {
            does_not_jump().await;
            works().await;
            ha.block_on(jumps());
            other.block_on(does_not_jump());
          });
        }
        jumps().await;
      });
    })
    .join()
    .unwrap();
  });
}

#[test]
fn enter_between_two_levels() {
  bounded(|| {
    for a in [one(), many()] {
      let b = paused();
      let (ha, hb) = (a.handle().clone(), b.handle().clone());
      let nest = move || {
        ha.block_on(async {
          {
            let _guard = hb.enter();
            ha.block_on(async {
              does_not_jump().await;
              works().await;
            });
            hb.block_on(jumps());
          }
          does_not_jump().await;
          works().await;
        });
      };
      nest();
      thread::spawn(nest).join().unwrap();
    }
  });
}

/// Dropped in the first level, which goes on, as do the second and a new call after both.
#[test]
fn the_runtime_ends_between_two_levels() {
  bounded(|| {
    for (runtime, is_paused) in [(one(), false), (many(), false), (paused(), true)] {
      let handle = runtime.handle().clone();
      let inner = handle.clone();
      let check = move || async move {
        if is_paused { jumps().await } else { works().await }
      };
      let other = one();
      handle.block_on(async move {
        check().await;
        inner.block_on(async {
          check().await;
          drop(runtime);
          check().await;
          inner.block_on(check());
        });
        check().await;
        other.block_on(async {
          works().await;
          inner.block_on(check());
          works().await;
        });
        inner.block_on(check());
      });
      handle.block_on(check());
      thread::spawn(move || handle.block_on(check())).join().unwrap();
    }
  });
}

/// A new runtime may get the memory of the old one: the old handle must not find it.
#[test]
fn a_new_runtime_after_one_that_ended() {
  bounded(|| {
    for _ in 0..20 {
      let old = paused();
      let handle = old.handle().clone();
      drop(old);
      let new = one();
      new.block_on(async {
        handle.block_on(jumps());
        works().await;
        does_not_jump().await;
      });
    }
  });
}

/// Handles of three runtimes on a worker of one of them.
#[test]
fn on_a_worker_with_other_handles() {
  bounded(|| {
    let (a, b, c) = (many(), many(), paused());
    let (hb, hc) = (b.handle().clone(), c.handle().clone());
    let task = a.spawn(async move {
      let ha = Handle::current();
      block_in_place(|| {
        hb.block_on(async {
          works().await;
          ha.block_on(async {
            works().await;
            hc.block_on(jumps());
            does_not_jump().await;
          });
          works().await;
        });
        hc.block_on(async {
          jumps().await;
          ha.block_on(does_not_jump());
          jumps().await;
        });
      });
      works().await;
    });
    a.block_on(task).unwrap();
  });
}
