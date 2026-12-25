//! Work for the worker comes from other threads at about the moment when it falls asleep. If nobody
//! ends its sleep, it sleeps for 100 ms. Run this on two and on more CPUs.
//!
//! **These tests can fail without a missed wake.** They only look at the clock: a round of 90 ms or more is slow, and more
//! than three slow rounds fail a test. If the system keeps one of the threads off the CPU for that long, its round is slow
//! too, which happens when other programs need the CPUs. So run them on a machine with free CPUs.
//!
//! To tell the two apart, compare how long each thread waited for a CPU during a slow round, the second number of
//! `/proc/self/task/*/schedstat` on Linux. After a missed wake the round takes just above 100 ms and no thread waited
//! that long. If a thread waited for about as long as the round took, it was the load.
//!
//! For the order of the steps under Miri see `interrupt.rs` in lion-reactor.
#![cfg(not(miri))]

use lion_executor::{spawn, Runtime};
use std::future::poll_fn;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering::SeqCst};
use std::sync::{Arc, Mutex};
use std::task::{Context, Poll, Waker};
use std::time::{Duration, Instant};

/// The worker falls asleep well within so many `spin_loop`s.
const MAX_DELAY: u32 = 1000;
const SLEPT: Duration = Duration::from_millis(90);

/// Set from one thread, awaited on another.
#[derive(Default)]
struct Bell {
  n_rings: AtomicUsize,
  waker: Mutex<Option<Waker>>,
}

impl Bell {
  fn ring(&self) {
    self.n_rings.fetch_add(1, SeqCst);
    let waker = self.waker.lock().unwrap().clone(); // It stays, so that several threads wake at once.
    if let Some(waker) = waker {
      waker.wake();
    }
  }

  fn poll(&self, n: usize, cx: &mut Context<'_>) -> Poll<()> {
    *self.waker.lock().unwrap() = Some(cx.waker().clone());
    if self.n_rings.load(SeqCst) >= n { Poll::Ready(()) } else { Poll::Pending }
  }

  async fn heard(&self, n: usize) {
    poll_fn(|cx| self.poll(n, cx)).await
  }
}

#[derive(Clone, Copy, PartialEq, Debug)]
enum Work {
  WakeTask,
  WakeBlockOn,
  Spawn,
}

/// In each round, each of `n_threads` threads brings work once, after a delay that differs each time.
fn stress(work: Work, n_threads: usize) {
  let n_rounds = 100_000;
  let runtime = Runtime::new().unwrap();
  let round = Arc::new(AtomicUsize::new(0));
  let main = Arc::new(Bell::default());
  let bells: Vec<_> = (0..n_threads).map(|_| Arc::new(Bell::default())).collect();
  let threads: Vec<_> = (0..n_threads)
    .map(|i| {
      let (round, main, bell, handle) = (round.clone(), main.clone(), bells[i].clone(), runtime.handle().clone());
      std::thread::spawn(move || {
        let mut random = i as u32 + 1;
        for r in 1..=n_rounds {
          while round.load(SeqCst) < r {
            std::thread::yield_now();
          }
          random = random.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
          for _ in 0..(random >> 16) % MAX_DELAY {
            std::hint::spin_loop();
          }
          match work {
            Work::WakeTask => bell.ring(),
            Work::WakeBlockOn => main.ring(),
            Work::Spawn => {
              let main = main.clone();
              drop(handle.spawn(async move { main.ring() }));
            }
          }
        }
      })
    })
    .collect();
  let mut n_slow = 0;
  runtime.block_on(async {
    if work == Work::WakeTask {
      for bell in bells {
        let main = main.clone();
        drop(spawn(async move {
          for r in 1..=n_rounds {
            bell.heard(r).await;
            main.ring();
          }
        }));
      }
    }
    for r in 1..=n_rounds {
      let start = Instant::now();
      round.store(r, SeqCst);
      main.heard(r * n_threads).await;
      n_slow += (start.elapsed() >= SLEPT) as usize;
      assert!(n_slow <= 3, "{work:?}, {n_threads} threads: {n_slow} of the first {r} rounds slept");
    }
  });
  threads.into_iter().for_each(|t| t.join().unwrap());
  println!("{work:?}, {n_threads} threads: {n_slow} of {n_rounds} rounds slept");
}

#[test]
fn a_wake_of_a_task_ends_the_sleep() {
  stress(Work::WakeTask, 1);
  stress(Work::WakeTask, 3);
}

#[test]
fn a_wake_of_block_on_ends_the_sleep() {
  stress(Work::WakeBlockOn, 1);
  stress(Work::WakeBlockOn, 3);
}

#[test]
fn a_spawn_ends_the_sleep() {
  stress(Work::Spawn, 1);
  stress(Work::Spawn, 3);
}

/// Only a worker that sleeps needs a system call. Counts the writes of the thread that spawns, as other tests of this process write too.
#[test]
#[cfg(target_os = "linux")]
fn wakes_of_a_busy_worker_make_no_system_call() {
  fn n_writes() -> u64 {
    let io = std::fs::read_to_string("/proc/thread-self/io").unwrap();
    io.lines().find_map(|l| l.strip_prefix("syscw: ")).unwrap().parse().unwrap()
  }
  let n_spawns = 100_000;
  let runtime = Runtime::new().unwrap();
  let handle = runtime.handle().clone();
  let is_over = Arc::new(AtomicBool::new(false));
  let thread = std::thread::spawn({
    let is_over = is_over.clone();
    move || {
      let before = n_writes();
      for _ in 0..n_spawns {
        drop(handle.spawn(async {}));
      }
      is_over.store(true, SeqCst);
      n_writes() - before
    }
  });
  // It always has something to do until the thread is done.
  runtime.block_on(async {
    while !is_over.load(SeqCst) {
      lion_utility::yield_now().await;
    }
  });
  let n = thread.join().unwrap();
  println!("{n} system calls for {n_spawns} spawns");
  // Some come at the end of a turn, while the worker looks whether it may sleep.
  assert!(n < n_spawns / 10, "{n} system calls for {n_spawns} spawns");
}
