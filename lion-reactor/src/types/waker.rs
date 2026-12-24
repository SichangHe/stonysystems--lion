use std::any::Any;
use std::cell::Cell;
use std::mem::ManuallyDrop;
use std::panic::{catch_unwind, resume_unwind, AssertUnwindSafe};
use std::task::Waker as StdWaker;
use vstd::prelude::*;
use crate::proof::park_events::*;
use crate::reactor::Reactor;
use crate::spec::types::WakerView;
use crate::types::{Duration, IoResult};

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
/// Not covered: a `park` also clones a socket's waker, not inside this function. If that is a user's and the
/// clone panics, the `park` ends at once, and a panic kept before comes out of the next one.
pub(crate) fn wake_in_park(waker: Waker) {
  let mut first = WAKER_PANIC.take().map(ManuallyDrop::into_inner);
  let result = catch_unwind(AssertUnwindSafe(|| waker.inner.wake()));
  keep_first(&mut first, result.err());
  WAKER_PANIC.set(first.map(ManuallyDrop::new));
}

verus! {

/// Shows that a waker was called, once.
pub(crate) tracked struct Called {
  ghost waker: WakerView,
}

impl Called {
  pub closed spec fn waker(self) -> WakerView {
    self.waker
  }
}

/// Calls a waker that was set where the reactor is not at hand, as on another thread.
///
/// Trusted: that the waker is really called. The reactor's log does not show the call.
/// TODO: a second log per reactor, of the wakers set elsewhere, would show it.
#[verifier::external_body]
pub(crate) fn call_waker_set_elsewhere(waker: Waker) -> (called: Tracked<Called>)
  ensures called@.waker() == waker@,
{
  let called = Tracked(Called { waker: waker@ });
  wake_in_park(waker);
  called
}

/// Only for the end of a park, as nothing after it may run.
#[verifier::external_body]
pub(crate) fn resume_waker_panic(
  _reactor: &Reactor,
  _before: Ghost<Reactor>,
  _timeout: Option<Duration>,
  _result: &IoResult<()>,
)
  requires
    is_one_park(
      _before@.log@, _reactor.log@, _timeout.deep_view(), _before@.resources.timer_map_view(),
      _reactor.resources.timer_map_view(), _reactor.registrations.polled(), _result@,
    ),
    _reactor.registrations.sources() == _before@.registrations.sources(),
{
  if let Some(panic) = WAKER_PANIC.take() {
    resume_unwind(ManuallyDrop::into_inner(panic));
  }
}

} // end verus!
