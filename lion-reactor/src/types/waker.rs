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

/// Wakes, and returns the panic of a user's waker.
fn wake_quietly(waker: StdWaker) -> Option<Panic> {
  catch_unwind(AssertUnwindSafe(|| waker.wake())).err()
}

/// Wakes all, also if one panics. The first panic then goes on.
pub fn wake_all(wakers: impl IntoIterator<Item = StdWaker>) {
  let mut first = None;
  for waker in wakers {
    keep_first(&mut first, wake_quietly(waker));
  }
  if let Some(panic) = first {
    resume_unwind(panic);
  }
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
pub(crate) fn wake_in_park(waker: Waker) {
  if let Some(panic) = wake_quietly(waker.inner) {
    let mut first = WAKER_PANIC.take();
    keep_first(&mut first, Some(panic));
    WAKER_PANIC.set(first);
  }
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
