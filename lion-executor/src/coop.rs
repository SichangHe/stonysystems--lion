#![cfg_attr(verus_keep_ghost, verus::trusted)]
//! A budget for each turn of a task: once operations that were ready at once have used it up, the
//! next ones say `Pending`, and the task goes on after the others. As Tokio's `task::coop`, but
//! cheap operations use less: a turn's end takes about as long as 40 of them.

use std::cell::Cell;
use std::future::{poll_fn, Future};
use std::marker::PhantomData;
use std::pin::Pin;
use std::task::{Context, Poll};
use crate::tls;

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
  fn drop(&mut self) {
    N_LEFT.set(self.0);
  }
}

pub(crate) fn start_turn() -> Restore {
  Restore(N_LEFT.replace(BUDGET))
}

/// Polls `operation` if the task has budget left. Only a ready one costs budget.
#[inline]
pub fn limited<T>(
  cx: &mut Context<'_>,
  cost: u32,
  operation: impl FnOnce(&mut Context<'_>) -> Poll<T>,
) -> Poll<T> {
  N_LEFT.with(|n_left| {
    if n_left.get() == 0 {
      return give_way(cx);
    }
    let result = operation(cx);
    if result.is_ready() {
      let n = n_left.get();
      if n != NO_LIMIT {
        n_left.set(n.saturating_sub(cost));
      }
    }
    result
  })
}

#[cold]
fn give_way<T>(cx: &Context<'_>) -> Poll<T> {
  tls::defer(cx);
  Poll::Pending
}

/// Runs `f` without a limit.
pub fn without_limit<T>(f: impl FnOnce() -> T) -> T {
  let _restore = Restore(N_LEFT.replace(NO_LIMIT));
  f()
}

pub fn has_budget_remaining() -> bool {
  N_LEFT.get() != 0
}

/// Costs as much as a system call. For loops that call nothing which counts.
pub async fn consume_budget() {
  poll_fn(|cx| limited(cx, SYSTEM_CALL, |_| Poll::Ready(()))).await
}

/// For a source that is no `Future`: whoever calls this gives way if the budget is used up. Costs as much as a
/// system call, unless what this returns is dropped without `made_progress`.
pub fn poll_proceed(cx: &mut Context<'_>) -> Poll<RestoreOnPending> {
  let n = N_LEFT.get();
  if n == 0 {
    return give_way(cx);
  }
  if n != NO_LIMIT {
    N_LEFT.set(n.saturating_sub(SYSTEM_CALL));
  }
  Poll::Ready(RestoreOnPending { n_left: Cell::new(n), _not_send: PhantomData })
}

#[must_use = "dropping it at once gives the budget back"]
#[derive(Debug)]
pub struct RestoreOnPending {
  /// From before. `NO_LIMIT` if there is nothing to give back.
  n_left: Cell<u32>,
  /// The budget is this thread's.
  _not_send: PhantomData<*mut ()>,
}

impl RestoreOnPending {
  pub fn made_progress(&self) {
    self.n_left.set(NO_LIMIT);
  }
}

impl Drop for RestoreOnPending {
  fn drop(&mut self) {
    if self.n_left.get() != NO_LIMIT {
      N_LEFT.set(self.n_left.get());
    }
  }
}

/// `future`, but it gives way if the budget is used up. Costs as much as a system call once it is ready.
pub fn cooperative<F: Future>(future: F) -> Coop<F> {
  Coop { future }
}

#[must_use = "futures do nothing unless polled"]
pub struct Coop<F> {
  future: F,
}

impl<F: Future> Future for Coop<F> {
  type Output = F::Output;

  fn poll(self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<F::Output> {
    // SAFETY: the field is never moved.
    let future = unsafe { self.map_unchecked_mut(|s| &mut s.future) };
    limited(cx, SYSTEM_CALL, |cx| future.poll(cx))
  }
}

/// `future` without a limit.
pub fn unconstrained<F>(future: F) -> Unconstrained<F> {
  Unconstrained { future }
}

#[must_use = "Unconstrained does nothing unless polled"]
pub struct Unconstrained<F> {
  future: F,
}

impl<F: Future> Future for Unconstrained<F> {
  type Output = F::Output;

  fn poll(self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<F::Output> {
    // SAFETY: the field is never moved.
    let future = unsafe { self.map_unchecked_mut(|s| &mut s.future) };
    without_limit(|| future.poll(cx))
  }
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
    without_limit(|| {
      assert!(spend());
      assert_eq!(N_LEFT.get(), NO_LIMIT);
    });
    assert!(!spend());
    drop(turn);
    assert!(spend());
  }
}
