use std::sync::Arc;
use std::sync::atomic::{AtomicU8, Ordering};
use vstd::prelude::*;

/// What `state` holds. The poll sleeps only from `ASLEEP`, which only `try_sleep` sets, and only
/// if there was no `wake` since the last `reset`.
const AWAKE: u8 = 0;
/// `wake` was called since the last `reset`.
const INTERRUPTED: u8 = 1;
/// The polling thread is in `epoll_wait`, or about to be, and no `wake` has come since.
const ASLEEP: u8 = 2;

/// Why no wake is lost. The executor resets, looks at its queues, and then calls `try_sleep` and
/// `epoll_wait`. A waker pushes, then calls `wake`. Each of `reset`, `wake` and `try_sleep` is one
/// atomic read and write of the same variable, so they have one order that all threads agree on.
/// The `wake` comes
/// - before the `reset`: that reads what the `wake` or a later one wrote, so the push is visible
///   to the look at the queues, and the executor does not sleep in this park at all;
/// - between the two: only a `reset` undoes `INTERRUPTED`, so `try_sleep` fails;
/// - after `try_sleep`: the first such `wake` finds `ASLEEP`, unless the sleep is over, and
///   writes to the eventfd. That ends the `epoll_wait`, also one that has not begun.
///
/// This needs no order between this variable and the queues beyond "push, then `wake`" and
/// "`reset`, then look", which acquire and release give. All are read-modify-writes, so that
/// a `reset` that reads the last of several wakes sees what each of them pushed.
pub struct InterruptHandleShared {
  waker: mio::Waker,
  state: AtomicU8,
}

#[derive(Clone)]
pub struct InterruptHandleInner(pub Arc<InterruptHandleShared>);

impl InterruptHandleInner {
  pub fn new(waker: mio::Waker) -> Self {
    InterruptHandleInner(Arc::new(InterruptHandleShared {
      waker,
      state: AtomicU8::new(AWAKE),
    }))
  }

  /// Takes a system call only if the polling thread sleeps, so never on that thread itself.
  pub fn wake(&self) {
    if self.0.state.swap(INTERRUPTED, Ordering::AcqRel) == ASLEEP {
      self.0.waker.wake().expect("failed to wake reactor");
    }
  }

  /// Returns whether `wake` was called since the last reset. What was sent before that call
  /// is visible afterwards; a later call interrupts the next park.
  pub fn reset(&self) -> bool {
    self.0.state.swap(AWAKE, Ordering::AcqRel) == INTERRUPTED
  }

  /// Whether the poll may sleep. If so, it must, and then call `end_sleep`.
  pub fn try_sleep(&self) -> bool {
    self.0.state.compare_exchange(AWAKE, ASLEEP, Ordering::AcqRel, Ordering::Acquire).is_ok()
  }

  /// Leaves `INTERRUPTED` as it is, for the next `reset`.
  pub fn end_sleep(&self) {
    let _ = self.0.state.compare_exchange(ASLEEP, AWAKE, Ordering::AcqRel, Ordering::Acquire);
  }

  pub fn is_interrupted(&self) -> bool {
    self.0.state.load(Ordering::Relaxed) == INTERRUPTED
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
