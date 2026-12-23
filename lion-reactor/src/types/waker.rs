use std::any::Any;
use std::cell::Cell;
use std::panic::{catch_unwind, resume_unwind, AssertUnwindSafe};
use std::task::Waker as StdWaker;
use vstd::prelude::*;
use crate::spec::types::WakerView;

verus! {

pub struct Waker {
  pub inner: StdWaker,
}

/// Whom a waker wakes.
pub uninterp spec fn wakes(waker: StdWaker) -> WakerView;

impl View for Waker {
  type V = WakerView;

  open spec fn view(&self) -> WakerView {
    wakes(self.inner)
  }
}

impl Clone for Waker {
  #[verifier::external_body]
  fn clone(&self) -> (result: Self)
    ensures
      result@ == self@
  {
    Waker {
      inner: self.inner.clone(),
    }
  }
}

impl Waker {
  pub fn from_std(waker: StdWaker) -> (result: Self)
    ensures result@ == wakes(waker),
  {
    Waker { inner: waker }
  }
}

} // end verus!

type Panic = Box<dyn Any + Send>;

thread_local! {
  /// The first panic of a waker in the running `park`.
  static WAKER_PANIC: Cell<Option<Panic>> = const { Cell::new(None) };
}

/// A panic's payload may panic when dropped, so the others are leaked.
fn keep_first(first: &mut Option<Panic>, next: Option<Panic>) {
  if first.is_none() {
    *first = next;
  } else {
    std::mem::forget(next);
  }
}

/// A panic waits until `resume_waker_panic`, so that `park` handles its other events first: the OS
/// does not send them again.
///
/// The waker may run another `park` on this thread. That one must not find this one's panic, so it is
/// set aside meanwhile. Nothing else that a `park` runs after its first wake is foreign code, so each
/// `park` starts with an empty `WAKER_PANIC`, and leaves it empty however it ends.
pub(crate) fn wake_in_park(waker: Waker) {
  let mut first = WAKER_PANIC.take();
  let result = catch_unwind(AssertUnwindSafe(|| waker.inner.wake()));
  keep_first(&mut first, result.err());
  WAKER_PANIC.set(first);
}

verus! {

/// To be called at the end of a park.
#[verifier::external_body]
pub(crate) fn resume_waker_panic() {
  if let Some(panic) = WAKER_PANIC.take() {
    resume_unwind(panic);
  }
}

} // end verus!
