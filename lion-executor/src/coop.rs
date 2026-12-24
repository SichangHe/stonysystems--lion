#![cfg_attr(verus_keep_ghost, verus::trusted)]
//! A budget for each poll of a task: once operations that were ready at once have used it up, the next ones say
//! `Pending`, and the task goes on after the others, as if it had called `yield_now`. As Tokio's `task::coop`, but
//! cheap operations use less: the end of a turn takes about as long as 40 of them.
//!
//! Only a new poll of the task brings a new budget. So another executor inside a task, such as
//! `futures::executor::block_on`, polls without end once the budget is used up. Tokio has the same limit.
//! It works in `block_in_place`, in `spawn_blocking` and with a `Runtime` of its own.
//!
//! TODO: slow: about 1 ns for each operation that is ready, so up to a tenth where a task handles many messages in a row.

use std::cell::Cell;
use std::task::{Context, Poll};

/// So a turn has at most 128 reads and writes, as many as Tokio's.
const BUDGET: u32 = 1024;

/// What an operation costs.
pub const CHEAP: u32 = 1;
pub const SYSTEM_CALL: u32 = 8;

/// Never counted down: a thread that polls no task gets no new budget.
const NO_LIMIT: u32 = u32::MAX;

thread_local! {
  static N_LEFT: Cell<u32> = const { Cell::new(NO_LIMIT) };
}

/// Sets the budget back when dropped.
pub(crate) struct Restore(u32);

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
  cost: u32,
  operation: impl FnOnce(&mut Context<'_>) -> Poll<T>,
) -> Poll<T> {
  if N_LEFT.get() == 0 {
    return give_way(cx);
  }
  let result = operation(cx);
  if result.is_ready() {
    // Read again: `operation` may have run code that costs, too.
    let n_left = N_LEFT.get();
    if n_left != NO_LIMIT {
      N_LEFT.set(n_left.saturating_sub(cost));
    }
  }
  result
}

/// As `yield_now`: wakes the caller's waker, which may be of a part of the task, as in `FuturesUnordered`.
#[cold]
fn give_way<T>(cx: &Context<'_>) -> Poll<T> {
  cx.waker().wake_by_ref();
  Poll::Pending
}

/// Runs `f` without a limit.
pub fn without_limit<T>(f: impl FnOnce() -> T) -> T {
  let _restore = Restore(N_LEFT.replace(NO_LIMIT));
  f()
}

#[cfg(test)]
mod tests {
  use super::*;
  use std::task::Waker;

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
  fn waiting_costs_nothing() {
    let _turn = start_turn();
    for _ in 0..2 * BUDGET {
      assert!(limited(&mut Context::from_waker(Waker::noop()), CHEAP, |_| Poll::<()>::Pending).is_pending());
    }
    assert_eq!(N_LEFT.get(), BUDGET);
  }
}
