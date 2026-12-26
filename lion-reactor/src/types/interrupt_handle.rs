use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
use vstd::prelude::*;

pub struct InterruptHandleShared {
  waker: mio::Waker,
  /// The worker sleeps, or is about to: whoever has work for it must end the sleep.
  asleep: AtomicBool,
}

#[derive(Clone)]
pub struct InterruptHandleInner(pub Arc<InterruptHandleShared>);

impl InterruptHandleInner {
  pub fn new(waker: mio::Waker) -> Self {
    InterruptHandleInner(Arc::new(InterruptHandleShared {
      waker,
      asleep: AtomicBool::new(false),
    }))
  }

  /// Ends the worker's sleep. Only the first caller in a sleep makes the system call, and nobody
  /// does while the worker is awake.
  ///
  /// The caller first puts the work where the worker looks before it sleeps, and the worker calls
  /// `will_sleep` before that look. Both change the same mutex or the same atomic there. So either
  /// the worker finds the work, or its `will_sleep` happens before this load, which then sees it.
  /// That is why `Relaxed` is enough here: nothing is passed on through the flag itself.
  // TODO: a thread that is paused between the swap and the system call delays the wakes of all others: they
  // see that the flag is down and return, and the worker may sleep on for up to 100 ms. Better: count the
  // sleeps in place of the flag. Each waker makes the call first, and then marks the sleep with this
  // number as ended, which cannot touch the next sleep. Costs a few more calls.
  // TODO: slower than with a system call for each wake: a thread that waits asleep for a task's answer, beside about 10
  // busy tasks, makes a third fewer round trips, 257 instead of 378 thousand per second. This wake returns
  // sooner now, so the thread probably goes to sleep more often before the answer is there. Not tried: let the thread spin longer
  // before it sleeps.
  pub fn wake(&self) {
    // The load first: a swap takes the cache line from the other wakers each time.
    if self.0.asleep.load(Ordering::Relaxed) && self.0.asleep.swap(false, Ordering::Relaxed) {
      self.0.waker.wake().expect("failed to wake reactor");
    }
  }

  /// For the worker, before it looks for work the last time.
  pub fn will_sleep(&self) {
    self.0.asleep.store(true, Ordering::Relaxed);
  }

  /// For the worker, once it does not sleep, or no more. It must look for work before its next sleep.
  pub fn awake(&self) {
    self.0.asleep.store(false, Ordering::Relaxed);
  }
}

verus! {

#[verifier::external_body]
pub struct InterruptHandle {
  pub(crate) inner: InterruptHandleInner,
}

impl View for InterruptHandle {
  type V = int;

  #[verifier::external_body]
  spec fn view(&self) -> int {
    unimplemented!()
  }
}

impl Clone for InterruptHandle {
  #[verifier::external_body]
  fn clone(&self) -> Self {
    InterruptHandle {
      inner: self.inner.clone(),
    }
  }
}

impl InterruptHandle {
  #[verifier::external_body]
  pub fn wake(&self) {
    self.inner.wake()
  }

  #[verifier::external_body]
  pub fn will_sleep(&self) {
    self.inner.will_sleep()
  }

  #[verifier::external_body]
  pub fn awake(&self) {
    self.inner.awake()
  }
}

}
