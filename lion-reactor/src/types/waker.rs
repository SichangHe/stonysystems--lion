use std::any::Any;
use std::cell::Cell;
use std::mem::ManuallyDrop;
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
  /// The first panic of a waker in the running `park`. Without a destructor: else a `park` in the
  /// destructor of another thread-local could find it gone, and panic.
  static WAKER_PANIC: Cell<Option<ManuallyDrop<Panic>>> = const { Cell::new(None) };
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
/// set aside meanwhile.
///
/// After its first wake, a `park` runs one more thing that can be foreign: it clones a socket's waker, not
/// inside this function. lion-utility gives only its own `Arc` there, which does not panic. So each `park`
/// starts with an empty `WAKER_PANIC`, and leaves it empty however it ends. For others that use
/// `ReactorHandle::set_waker`, a clone that panics ends the `park` at once, and a panic kept before comes out
/// of the next one.
pub(crate) fn wake_in_park(waker: Waker) {
  let mut first = WAKER_PANIC.take().map(ManuallyDrop::into_inner);
  let result = catch_unwind(AssertUnwindSafe(|| waker.inner.wake()));
  keep_first(&mut first, result.err());
  WAKER_PANIC.set(first.map(ManuallyDrop::new));
}

verus! {

/// To be called at the end of a park.
#[verifier::external_body]
pub(crate) fn resume_waker_panic() {
  if let Some(panic) = WAKER_PANIC.take() {
    resume_unwind(ManuallyDrop::into_inner(panic));
  }
}

} // end verus!
