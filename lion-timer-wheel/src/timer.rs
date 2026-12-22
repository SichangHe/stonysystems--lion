//! One timer: a single reference-counted allocation, held by whoever waits for it and, while
//! it is in the wheel, by the wheel's entry for it.

use crate::wheel::{Entry, TimerWheel, WheelPos};
use std::cell::UnsafeCell;
use std::sync::Arc;
use std::task::Waker;
use vstd::prelude::*;

struct State {
  deadline: u64,
  /// Where the wheel's entry is, if there is one.
  pos: Option<WheelPos>,
  waker: Option<Waker>,
}

verus! {

#[verifier::external_body]
pub struct Timer {
  /// The `TimerWheel::id` of the only wheel that may use `state`.
  wheel: u64,
  state: UnsafeCell<State>,
}

}

/// `state` is reached only by the last owner or through a borrow of the one wheel that `wheel`
/// names: exclusive to change it, shared to read it. No two wheels have the same id.
unsafe impl Send for Timer {}
unsafe impl Sync for Timer {}

impl TimerWheel {
  /// Whether this wheel made the timer.
  #[inline(always)]
  pub fn owns(&self, timer: &Timer) -> bool {
    timer.wheel == self.id
  }

  #[inline(always)]
  fn state<'a>(&'a self, timer: &'a Timer) -> &'a State {
    assert!(self.owns(timer));
    // SAFETY: see `Sync`.
    unsafe { &*timer.state.get() }
  }

  #[inline(always)]
  fn state_mut<'a>(&'a mut self, timer: &'a Timer) -> &'a mut State {
    assert!(self.owns(timer));
    // SAFETY: see `Sync`.
    unsafe { &mut *timer.state.get() }
  }

  pub fn new_timer(&self) -> Arc<Timer> {
    let state = State { deadline: 0, pos: None, waker: None };
    Arc::new(Timer { wheel: self.id, state: UnsafeCell::new(state) })
  }

  /// Returns the waker that this one replaces. Dropping a waker can run any code, so do that
  /// when nothing borrows the wheel.
  #[inline]
  pub fn replace_waker(&mut self, timer: &Timer, waker: Waker) -> Option<Waker> {
    self.state_mut(timer).waker.replace(waker)
  }

  #[inline]
  pub fn take_waker(&mut self, timer: &Timer) -> Option<Waker> {
    self.state_mut(timer).waker.take()
  }

  /// The deadline of the timer, if it is in the wheel.
  #[inline]
  pub fn get_deadline(&self, timer: &Timer) -> Option<u64> {
    let state = self.state(timer);
    state.pos.map(|_| state.deadline)
  }
}

verus! {

// No `ensures` on these two: that a timer knows its place is still to prove.

#[verifier::external_body]
#[inline(always)]
pub(crate) fn timer_pos(wheel: &TimerWheel, timer: &Timer) -> Option<WheelPos> {
  if wheel.owns(timer) { wheel.state(timer).pos } else { None }
}

impl TimerWheel {
  #[verifier::external_body]
  #[inline(always)]
  pub(crate) fn set_pos(&mut self, entry: &Entry, pos: Option<WheelPos>)
    ensures *final(self) == *old(self),
  {
    let state = self.state_mut(&entry.timer);
    state.deadline = entry.deadline;
    state.pos = pos;
  }
}

}
