#![cfg_attr(verus_keep_ghost, verus::trusted)]
//! A budget for each poll of a task: once operations that were ready at once have used it up, the next ones say
//! `Pending`, and the task goes on after the others, as if it had called `yield_now`. As Tokio's `task::coop`, but
//! cheap operations use less: the end of a turn takes about as long as 40 of them.
//!
//! Another executor inside a task, such as `futures::executor::block_on`, polls until its future ends, all in one turn. So that it
//! ends, operations go on after `MAX_REFUSALS`. In Tokio, they never do. Its worker serves nobody meanwhile.
//!
//! So does a loop around `tokio::select!` with a branch that is always ready and not counted: a refused branch never makes it end.
//! Tokio's `select!` looks at Tokio's budget, not at this one.
//!
//! Operations with the task's own waker and those with others are counted apart, so that a task that uses `now_or_never` many times
//! between two `.await`s gives way.
//!
//! TODO: such a mix still keeps the others waiting for ever if both have the same kind of waker, for example inside `FuturesUnordered`, and
//! if awaits and tries together are exactly 2048, or 4096 and so on, in each round: then each `.await` comes while operations go on. No rule
//! that only counts can tell it from another executor.
//!
//! TODO: a part of a task that is always ready uses up each turn, and the parts that are polled after it are refused each time: with
//! `futures::join!`, for ever. As in Tokio, whose own `join!` polls another part first each time.
//!
//! TODO: slow: about 1 ns for each operation that is ready, so up to a tenth where a task handles many messages in a row.

use crate::tls::is_own_waker;
use std::cell::Cell;
use std::task::{Context, Poll};

/// So a turn has at most 128 reads and writes, as many as Tokio's, before the first refusal.
const BUDGET: i32 = 1024;

/// More than most tasks have parts that are refused in one turn. With more, a turn is longer.
const MAX_REFUSALS: i32 = 1024;

/// So many operations are refused, the next `BUDGET` are not, and so on.
const PERIOD: i32 = MAX_REFUSALS + BUDGET;

/// What an operation costs.
pub const CHEAP: i32 = 1;
pub const SYSTEM_CALL: i32 = 8;

/// Never counted down: a thread that polls no task gets no new budget.
const NO_LIMIT: i32 = i32::MAX;

thread_local! {
  /// From 0 down, the budget is used up. Then it is `-(own * PERIOD + others)`: how many operations came since in this
  /// `PERIOD`, with the task's own waker and with others.
  static N_LEFT: Cell<i32> = const { Cell::new(NO_LIMIT) };
}

/// Sets the budget back when dropped.
pub(crate) struct Restore(i32);

impl Drop for Restore {
  #[inline(always)]
  fn drop(&mut self) {
    N_LEFT.set(self.0);
  }
}

#[inline(always)]
pub(crate) fn start_turn() -> Restore {
  Restore(N_LEFT.replace(BUDGET))
}

/// Polls `operation` if the task has budget left. Only a ready one costs budget: one that has to wait ends the turn anyway.
#[inline]
pub fn limited<T>(
  cx: &mut Context<'_>,
  cost: i32,
  operation: impl FnOnce(&mut Context<'_>) -> Poll<T>,
) -> Poll<T> {
  if N_LEFT.get() <= 0 && gives_way(cx) {
    return Poll::Pending;
  }
  let result = operation(cx);
  if result.is_ready() {
    // Read again: `operation` may have run code that costs, too.
    let n_left = N_LEFT.get();
    if n_left != NO_LIMIT {
      // Not more if `operation` was refused inside, but is ready all the same.
      N_LEFT.set(if n_left > 0 { (n_left - cost).max(0) } else { n_left });
    }
  }
  result
}

/// Whether the caller must say `Pending`. Then this has woken the caller's waker, as `yield_now` does. That may be the waker of
/// a part of the task, as in `FuturesUnordered`.
#[cold]
fn gives_way(cx: &Context<'_>) -> bool {
  let n = -N_LEFT.get();
  let (mut own, mut others) = (n / PERIOD, n % PERIOD);
  let count = if is_own_waker(cx.waker()) { &mut own } else { &mut others };
  let is_refused = *count < MAX_REFUSALS;
  *count = (*count + 1) % PERIOD;
  // Before the wake, which may run any code.
  N_LEFT.set(-(own * PERIOD + others));
  if is_refused {
    cx.waker().wake_by_ref();
  }
  is_refused
}

/// Runs `f` without a limit.
pub fn without_limit<T>(f: impl FnOnce() -> T) -> T {
  let _restore = Restore(N_LEFT.replace(NO_LIMIT));
  f()
}

#[cfg(test)]
mod tests {
  use super::*;
  use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
  use std::sync::Arc;
  use std::task::{Wake, Waker};

  fn spend() -> bool {
    limited(&mut Context::from_waker(Waker::noop()), SYSTEM_CALL, |_| Poll::Ready(())).is_ready()
  }

  #[test]
  fn only_a_turn_counts() {
    assert!(spend());
    assert_eq!(N_LEFT.get(), NO_LIMIT);
    let turn = start_turn();
    assert!((0..BUDGET / SYSTEM_CALL).all(|_| spend()));
    assert!(!spend());
    let inner = start_turn();
    assert!(spend());
    drop(inner);
    without_limit(|| {
      assert!(spend());
      assert_eq!(N_LEFT.get(), NO_LIMIT);
    });
    assert!(!spend());
    drop(turn);
    assert!(spend());
  }

  #[test]
  fn each_refusal_wakes_and_after_many_others_go_on() {
    struct Counts(AtomicUsize);
    impl Wake for Counts {
      fn wake(self: Arc<Self>) {
        self.0.fetch_add(1, Relaxed);
      }
    }
    let counts = Arc::new(Counts(AtomicUsize::new(0)));
    let waker = counts.clone().into();
    let mut poll = || limited(&mut Context::from_waker(&waker), CHEAP, |_| Poll::Ready(())).is_ready();
    let _turn = start_turn();
    for round in 0..3 {
      assert!((0..BUDGET).all(|_| poll()));
      for n in 1..=MAX_REFUSALS {
        assert!(!poll());
        assert_eq!(counts.0.load(Relaxed), (round * MAX_REFUSALS + n) as usize);
      }
    }
    // A new turn starts anew, whatever the one around it was refused.
    let inner = start_turn();
    assert!((0..BUDGET).all(|_| poll()) && !poll());
    drop(inner);
    assert!(poll());
  }

  #[test]
  fn waiting_costs_nothing() {
    let _turn = start_turn();
    for _ in 0..2 * BUDGET {
      assert!(limited(&mut Context::from_waker(Waker::noop()), CHEAP, |_| Poll::<()>::Pending).is_pending());
    }
    assert_eq!(N_LEFT.get(), BUDGET);
  }
}
