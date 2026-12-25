//! The rule of `InterruptHandle`, without an executor: the worker calls `will_sleep`, looks for work, and
//! sleeps if there is none; whoever brings work puts it there and calls `wake`. Miri with many seeds
//! reports a lost wake as a deadlock, also if it is lost only because a memory order is too weak.

use lion_reactor::{IoResult, Reactor};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering::{AcqRel, Relaxed}};
use std::sync::{mpsc, Mutex};
use std::time::{Duration, Instant};

/// Where the worker looks. The executor has both kinds: its queue, and the flag of `block_on`.
trait Place: Default + Sync {
  fn put(&self);
  /// Whether something was there.
  fn take(&self) -> bool;
}

#[derive(Default)]
struct Queue(Mutex<bool>);

impl Place for Queue {
  fn put(&self) {
    *self.0.lock().unwrap() = true;
  }

  fn take(&self) -> bool {
    std::mem::take(&mut *self.0.lock().unwrap())
  }
}

#[derive(Default)]
struct Flag(AtomicBool);

impl Place for Flag {
  fn put(&self) {
    self.0.swap(true, AcqRel);
  }

  fn take(&self) -> bool {
    self.0.swap(false, AcqRel)
  }
}

/// Each thread brings work again and again, each time after the worker took the last.
fn worker_gets_all<P: Place>(n_threads: usize) {
  let n_rounds = if cfg!(miri) { 4 } else { 50_000 };
  let IoResult::Ok((mut reactor, interrupt)) = Reactor::new() else { panic!("no reactor") };
  let place = P::default();
  // Relaxed: `place` passes them on.
  let brought: Vec<_> = (0..n_threads).map(|_| AtomicUsize::new(0)).collect();
  // What a lost wake would lead to. Miri needs no limit.
  let limit = (!cfg!(miri)).then_some(Duration::from_secs(5));
  std::thread::scope(|scope| {
    let mut threads: Vec<_> = brought.iter().map(|brought| {
      let (interrupt, place) = (interrupt.clone(), &place);
      let (go_on, may_go_on) = mpsc::channel();
      scope.spawn(move || {
        for i in 0..n_rounds {
          for _ in 0..i % 50 {
            std::hint::spin_loop();
          }
          brought.store(i + 1, Relaxed);
          place.put();
          interrupt.wake();
          if may_go_on.recv().is_err() {
            return;
          }
        }
      });
      (brought, 0, go_on)
    }).collect();
    while threads.iter().any(|(_, n_taken, _)| *n_taken < n_rounds) {
      interrupt.will_sleep();
      if place.take() {
        interrupt.awake();
        for (brought, n_taken, go_on) in &mut threads {
          let n = brought.load(Relaxed);
          if n > *n_taken {
            *n_taken = n;
            go_on.send(()).unwrap();
          }
        }
      } else {
        let start = Instant::now();
        let _ = reactor.park(limit.map(|d| lion_reactor::Duration::from_millis(d.as_millis() as u64)));
        interrupt.awake();
        assert!(limit.is_none_or(|limit| start.elapsed() < limit), "a wake was lost");
      }
    }
  });
}

#[test]
fn work_in_a_queue_ends_the_sleep() {
  worker_gets_all::<Queue>(1);
  worker_gets_all::<Queue>(2);
}

#[test]
fn a_flag_ends_the_sleep() {
  worker_gets_all::<Flag>(1);
  worker_gets_all::<Flag>(2);
}
