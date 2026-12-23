use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
use vstd::prelude::*;

pub struct InterruptHandleShared {
  waker: mio::Waker,
  notified: AtomicBool,
}

#[derive(Clone)]
pub struct InterruptHandleInner(pub Arc<InterruptHandleShared>);

impl InterruptHandleInner {
  pub fn new(waker: mio::Waker) -> Self {
    InterruptHandleInner(Arc::new(InterruptHandleShared {
      waker,
      notified: AtomicBool::new(false),
    }))
  }

  pub fn wake(&self) {
    if !self.0.notified.swap(true, Ordering::AcqRel) {
      self.0.waker.wake().expect("failed to wake reactor");
    }
  }

  /// As `wake`, for the thread that polls: it does not sleep now, so there is nothing to write.
  ///
  /// `Registrations::poll` looks at the flag last thing before `epoll_wait`, on this same thread,
  /// so it sees this call, whatever ran in between: only `reset` clears the flag, and that is
  /// also called on this thread, before the executor looks at its queues.
  ///
  /// A `wake` that comes now from another thread finds the flag set and writes nothing. That
  /// is safe for the same reason: the flag stays set, so the poll does not sleep. If the poll
  /// finds the flag clear, no `wake` has skipped its write since the last `reset`, and a later
  /// one writes. It must be a swap: a plain store would hide such a `wake`, and what it sent,
  /// from the `reset` that reads the flag.
  pub fn wake_here(&self) {
    self.0.notified.swap(true, Ordering::AcqRel);
  }

  /// Whether the next poll must not sleep.
  pub fn is_set(&self) -> bool {
    self.0.notified.load(Ordering::Relaxed)
  }

  /// Returns whether `wake` was called since the last reset. What was sent before that call
  /// is visible afterwards; a later call interrupts the next park.
  pub fn reset(&self) -> bool {
    self.0.notified.swap(false, Ordering::AcqRel)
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
  pub fn reset(&self) -> bool {
    self.inner.reset()
  }
}

}

impl InterruptHandle {
  /// `wake`, if the caller is on the thread that polls.
  pub fn wake_here(&self) {
    self.inner.wake_here()
  }
}
