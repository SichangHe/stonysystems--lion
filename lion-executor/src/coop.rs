#![cfg_attr(verus_keep_ghost, verus::trusted)]
//! A budget for each poll of a task: once operations that were ready at once have used it up, the next ones say
//! `Pending`, and the task goes on after the others, as if it had called `yield_now`. As Tokio's `task::coop`, but
//! cheap operations use less: the end of a turn takes about as long as 40 of them.
//!
//! A poll that goes on after `MAX_REFUSALS` gets a new budget: that is most likely another executor inside the task, such as
//! `futures::executor::block_on`, which would else poll without end, as in Tokio. Its worker serves nobody meanwhile.
//!
//! TODO: slow: about 1 ns for each operation that is ready, so up to a tenth where a task handles many messages in a row.

use std::cell::Cell;
use std::task::{Context, Poll};

/// So a turn has at most 128 reads and writes, as many as Tokio's.
const BUDGET: i32 = 1024;

/// More than most tasks have parts that are polled in one turn, as each may be refused once. With more parts, a turn is
/// longer: by one budget for each so many.
const MAX_REFUSALS: i32 = 1024;

/// What an operation costs.
pub const CHEAP: i32 = 1;
pub const SYSTEM_CALL: i32 = 8;

/// Never counted down: a thread that polls no task gets no new budget.
const NO_LIMIT: i32 = i32::MAX;

thread_local! {
  /// Below 0: how often the poll was refused since the budget was used up.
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
  let n_left = N_LEFT.get();
  if n_left <= -MAX_REFUSALS {
    N_LEFT.set(BUDGET);
    return false;
  }
  // Before the wake, which may run any code.
  N_LEFT.set(n_left - 1);
  cx.waker().wake_by_ref();
  true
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
  fn each_refusal_wakes_and_many_bring_a_new_budget() {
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
