//! The flags of a task under wakes from several threads at once. Run these under Miri too: it
//! shows a poll old values unless something orders the write before it.

use lion_executor::{spawn, Runtime};
use lion_utility::yield_now;
use std::future::{poll_fn, Future};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering::Relaxed, Ordering::SeqCst};
use std::sync::{Arc, Mutex};
use std::task::{Context, Poll, Waker};

/// Enough turns of the worker for all that waits.
const N_TURNS: usize = 12;

fn runtime() -> Runtime {
  Runtime::new().unwrap()
}

const N_THREADS: usize = 3;
const N_ROUNDS: usize = if cfg!(miri) { 2 } else { 1000 };

/// Lets the other tasks run `n` times.
async fn turns(n: usize) {
  let mut left = n;
  poll_fn(|cx| {
    if left == 0 {
      return Poll::Ready(());
    }
    left -= 1;
    cx.waker().wake_by_ref();
    Poll::Pending
  })
  .await
}

/// Runs `poll` in a task until its waker is in the slot that comes back.
async fn wait_for_first_poll(poll: impl FnMut(&mut Context<'_>) -> Poll<()> + Send + 'static) -> Waker {
  let slot = Arc::new(Mutex::new(None));
  let slot2 = slot.clone();
  let mut poll = poll;
  drop(spawn(poll_fn(move |cx| {
    slot2.lock().unwrap().get_or_insert_with(|| cx.waker().clone());
    poll(cx)
  })));
  loop {
    if let Some(waker) = slot.lock().unwrap().take() {
      return waker;
    }
    turns(1).await;
  }
}

/// All those wakes come between two turns of the worker, so only the first may queue the task.
#[test]
fn many_wakes_queue_a_task_once() {
  let n_wakes = if cfg!(miri) { 10 } else { 10_000 };
  runtime().block_on(spawn(async move {
    let n_polls = Arc::new(AtomicUsize::new(0));
    let n_polls2 = n_polls.clone();
    let waker = wait_for_first_poll(move |_| {
      n_polls2.fetch_add(1, SeqCst);
      Poll::Pending
    })
    .await;
    turns(N_TURNS).await;
    let before = n_polls.load(SeqCst);
    let threads = [(); N_THREADS].map(|_| {
      let waker = waker.clone();
      std::thread::spawn(move || (0..n_wakes).for_each(|_| waker.wake_by_ref()))
    });
    for thread in threads {
      thread.join().unwrap();
    }
    waker.wake();
    turns(N_TURNS).await;
    assert_eq!(n_polls.load(SeqCst), before + 1);
  }))
  .unwrap();
}

/// When the threads wake the task.
#[derive(Clone, Copy, PartialEq)]
enum When {
  /// It is idle, and the worker does not get to its next poll before all of them did.
  BeforeAPoll,
  /// All during one poll.
  InAPoll,
  /// All during one poll, which then yields.
  InAPollThatYields,
  /// Whenever they get to it, while the task yields a few times.
  AtAnyTime,
}

/// Each thread writes and then wakes. Only one of the wakes may win, but the task must see what
/// the others wrote as well: they do not wake it again. Nothing else here orders the writes.
fn writes_before_wakes_are_seen(when: When) {
  let runtime = runtime();
  for round in 0..N_ROUNDS {
    runtime.block_on(async {
      let written = Arc::new([(); N_THREADS].map(|_| AtomicBool::new(false)));
      let is_done = Arc::new(AtomicBool::new(false));
      let n_woke = Arc::new(AtomicUsize::new(0));
      let (written2, is_done2, n_woke2) = (written.clone(), is_done.clone(), n_woke.clone());
      let all_woke = move || n_woke2.load(Relaxed) == N_THREADS;
      let all_woke2 = all_woke.clone();
      let may_wait = Arc::new(AtomicBool::new(false));
      let may_wait2 = may_wait.clone();
      let may_end = Arc::new(AtomicBool::new(false));
      let mut n_polls = 0;
      let waker = wait_for_first_poll(move |cx| {
        if written2.iter().all(|w| w.load(Relaxed)) {
          is_done2.store(true, SeqCst);
          return Poll::Ready(());
        }
        n_polls += 1;
        let mut yields = when == When::AtAnyTime && n_polls < 4;
        if may_wait2.swap(false, SeqCst) {
          while !all_woke2() {
            std::thread::yield_now();
          }
          yields = when == When::InAPollThatYields;
        }
        if yields {
          assert!(std::pin::pin!(yield_now()).poll(cx).is_pending());
        }
        Poll::Pending
      })
      .await;
      if matches!(when, When::InAPoll | When::InAPollThatYields) {
        may_wait.store(true, SeqCst);
        waker.wake_by_ref();
      }
      if when == When::BeforeAPoll {
        let is_done = is_done.clone();
        drop(spawn(async move {
          while !is_done.load(Relaxed) {
            turns(1).await;
          }
        }));
        turns(1).await;
      }
      let threads = [0, 1, 2].map(|i| {
        let (waker, written, n_woke) = (waker.clone(), written.clone(), n_woke.clone());
        let (may_wait, may_end) = (may_wait.clone(), may_end.clone());
        std::thread::spawn(move || {
          // Until the poll has begun, if it matters.
          while may_wait.load(Relaxed) {
            std::thread::yield_now();
          }
          (0..(round * (i + 1)) % 50).for_each(|_| std::hint::spin_loop());
          written[i].store(true, Relaxed);
          waker.wake_by_ref();
          n_woke.fetch_add(1, Relaxed);
          // The end of a thread would order its writes too, and so hide what this is about.
          while !may_end.load(Relaxed) {
            std::thread::yield_now();
          }
        })
      });
      while !all_woke() {
        if when == When::BeforeAPoll {
          std::thread::yield_now();
        } else {
          turns(1).await;
        }
      }
      turns(N_TURNS).await;
      let all_seen = is_done.swap(true, SeqCst);
      may_end.store(true, Relaxed);
      for thread in threads {
        thread.join().unwrap();
      }
      assert!(all_seen, "round {round}: a write was not seen");
    });
  }
}

#[test]
fn a_poll_sees_what_was_written_before_each_wake() {
  writes_before_wakes_are_seen(When::BeforeAPoll);
}

#[test]
fn a_poll_sees_what_was_written_before_wakes_in_the_last_poll() {
  writes_before_wakes_are_seen(When::InAPoll);
}

#[test]
fn also_if_that_poll_yielded() {
  writes_before_wakes_are_seen(When::InAPollThatYields);
}

#[test]
fn also_if_the_wakes_come_at_any_time() {
  writes_before_wakes_are_seen(When::AtAnyTime);
}

/// The same for the future of `block_on`, which has a flag instead of a place in a queue: the
/// first poll after all wakes must see all writes.
#[test]
fn block_on_sees_what_was_written_before_each_wake() {
  let runtime = runtime();
  for round in 0..N_ROUNDS {
    let written = Arc::new([(); N_THREADS].map(|_| AtomicBool::new(false)));
    let n_woke = Arc::new(AtomicUsize::new(0));
    let may_end = Arc::new(AtomicBool::new(false));
    let mut threads = Vec::new();
    let mut is_first = true;
    let all_seen = runtime.block_on(poll_fn(|cx| {
      if !std::mem::take(&mut is_first) {
        return Poll::Ready(written.iter().all(|w| w.load(Relaxed)));
      }
      threads.extend([0, 1, 2].map(|i| {
        let (waker, written) = (cx.waker().clone(), written.clone());
        let (n_woke, may_end) = (n_woke.clone(), may_end.clone());
        std::thread::spawn(move || {
          written[i].store(true, Relaxed);
          waker.wake_by_ref();
          n_woke.fetch_add(1, Relaxed);
          while !may_end.load(Relaxed) {
            std::thread::yield_now();
          }
        })
      }));
      while n_woke.load(Relaxed) < N_THREADS {
        std::thread::yield_now();
      }
      Poll::Pending
    }));
    may_end.store(true, Relaxed);
    threads.into_iter().for_each(|t| t.join().unwrap());
    assert!(all_seen, "round {round}: a write was not seen");
  }
}

/// A poll may run another runtime inside, whose tasks yield. The outer task's own wake must survive that, and
/// theirs must not count as its own.
#[test]
fn a_runtime_inside_a_poll_leaves_the_yield_alone() {
  for yields_before in [true, false] {
    let n_polls = Arc::new(AtomicUsize::new(0));
    let n_polls2 = n_polls.clone();
    runtime().block_on(async move {
      drop(spawn(poll_fn(move |cx| {
        if n_polls2.fetch_add(1, SeqCst) > 0 {
          return Poll::<()>::Pending;
        }
        if yields_before {
          cx.waker().wake_by_ref();
        }
        runtime().block_on(async { spawn(turns(3)).await.unwrap() });
        Poll::Pending
      })));
      turns(N_TURNS).await;
      spawn(turns(N_TURNS)).await.unwrap();
    });
    assert_eq!(n_polls.load(SeqCst), 1 + yields_before as usize);
  }
}
