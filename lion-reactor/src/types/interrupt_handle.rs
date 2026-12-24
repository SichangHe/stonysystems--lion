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

  // TODO: a thread that is paused between the two steps delays the wakes of all others: they see the flag
  // and return, and the worker may sleep on for up to 100 ms.
  pub fn wake(&self) {
    if !self.0.notified.swap(true, Ordering::AcqRel) {
      self.0.waker.wake().expect("failed to wake reactor");
    }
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
