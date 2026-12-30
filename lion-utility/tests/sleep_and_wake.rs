//! Work for the worker comes from other threads at about the moment when it falls asleep. If nobody
//! ends its sleep, it sleeps for 100 ms. Run this on two and on more CPUs.
//!
//! A round is also slow if the system keeps one of its threads off the CPU, which happens when other programs need the
//! CPUs. Such rounds are left out and counted. A wake was missed if the round took long after all work was brought, and
//! the threads that had to run then did not wait for a CPU. Only Linux tells how long they waited. If too many rounds
//! are left out, the test fails, too, as it says nothing then.
//!
//! For the order of the steps under Miri see `interrupt.rs` in lion-reactor.
#![cfg(not(miri))]

use lion_executor::{spawn, Runtime};
use std::future::poll_fn;
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering::SeqCst};
use std::sync::{Arc, Mutex};
use std::task::{Context, Poll, Waker};
use std::time::{Duration, Instant};

/// The worker falls asleep well within so many `spin_loop`s.
const MAX_DELAY: u32 = 1000;
const SLEPT: Duration = Duration::from_millis(90);
/// Without the time in which a thread waited for a CPU. Far from both a prompt wake and a full sleep.
const MISSED: Duration = Duration::from_millis(50);
/// How old a note of the threads' waits may get. What they waited before the round, but after the note, is counted in.
const NOTE_AGE: Duration = Duration::from_millis(10);
const MAX_LEFT_OUT: usize = 100;

thread_local!(static THREAD_ID: u64 = {
  // PID/task/TID
  let link = std::fs::read_link("/proc/thread-self").ok();
  link.and_then(|link| link.file_name()?.to_str()?.parse().ok()).unwrap_or(0)
});

/// How long the thread has been ready to run, but had no CPU, since it began. Zero if the system does not tell.
fn waited_for_cpu(thread_id: u64) -> Duration {
  let stat = std::fs::read_to_string(format!("/proc/self/task/{thread_id}/schedstat"));
  let nanos = stat.ok().and_then(|stat| stat.split_whitespace().nth(1)?.parse().ok());
  Duration::from_nanos(nanos.unwrap_or(0))
}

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
  let begin = Instant::now();
  // When the last thread had brought its work, in nanoseconds since `begin`.
  let brought = Arc::new(AtomicU64::new(0));
  // The thread that ran a task last.
  let worker = Arc::new(AtomicU64::new(0));
  let main = Arc::new(Bell::default());
  let bells: Vec<_> = (0..n_threads).map(|_| Arc::new(Bell::default())).collect();
  let threads: Vec<_> = (0..n_threads)
    .map(|i| {
      let (round, main, bell, handle) = (round.clone(), main.clone(), bells[i].clone(), runtime.handle().clone());
      let (brought, worker) = (brought.clone(), worker.clone());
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
              let (main, worker) = (main.clone(), worker.clone());
              drop(handle.spawn(async move {
                worker.store(THREAD_ID.with(|id| *id), SeqCst);
                main.ring()
              }));
            }
          }
          brought.fetch_max(begin.elapsed().as_nanos() as u64, SeqCst);
        }
      })
    })
    .collect();
  let (mut n_missed, mut n_left_out) = (0, 0);
  runtime.block_on(async {
    if work == Work::WakeTask {
      for bell in bells {
        let (main, worker) = (main.clone(), worker.clone());
        drop(spawn(async move {
          for r in 1..=n_rounds {
            bell.heard(r).await;
            worker.store(THREAD_ID.with(|id| *id), SeqCst);
            main.ring();
          }
        }));
      }
    }
    let this_thread = THREAD_ID.with(|id| *id);
    let waits = || {
      let worker = worker.load(SeqCst);
      let of_worker = if worker == this_thread { Duration::ZERO } else { waited_for_cpu(worker) };
      (worker, waited_for_cpu(this_thread) + of_worker)
    };
    let (mut noted_at, mut noted) = (Instant::now(), waits());
    for r in 1..=n_rounds {
      let start = Instant::now();
      round.store(r, SeqCst);
      main.heard(r * n_threads).await;
      let end = Instant::now();
      if end - start >= SLEPT {
        let since_brought = (end - begin).saturating_sub(Duration::from_nanos(brought.load(SeqCst)));
        let now = waits();
        // The worker of the note may be another thread, of which nothing is known then.
        let waited = if now.0 == noted.0 { now.1.saturating_sub(noted.1) } else { Duration::ZERO };
        let is_missed = since_brought.saturating_sub(waited) >= MISSED;
        n_missed += is_missed as usize;
        n_left_out += !is_missed as usize;
        println!(
          "{work:?}, {n_threads} threads, round {r}: {:?}, {since_brought:?} of it after all work was brought, waited {waited:?} for a CPU: {}",
          end - start, if is_missed { "missed wake" } else { "left out" },
        );
        assert!(n_left_out <= MAX_LEFT_OUT, "too many rounds left out to say anything: run this with free CPUs");
      }
      if noted_at.elapsed() >= NOTE_AGE {
        (noted_at, noted) = (Instant::now(), waits());
      }
    }
  });
  threads.into_iter().for_each(|t| t.join().unwrap());
  println!("{work:?}, {n_threads} threads: of {n_rounds} rounds, {n_missed} missed a wake, {n_left_out} left out");
  assert_eq!(n_missed, 0, "a wake did not end the sleep");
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
  // Some come at the end of a turn, while the worker looks whether it may sleep: 1 to 13% of the spawns.
  assert!(n < n_spawns / 2, "{n} system calls for {n_spawns} spawns");
}
