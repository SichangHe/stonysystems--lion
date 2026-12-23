use lion_reactor::{clock, Reactor as LionReactor};
use std::cell::RefCell;
use std::rc::Rc;
use super::{Duration, Instant};
use vstd::prelude::*;

verus! {

/// Shared with the guards that make it the current one. Borrowed for one call at a time.
#[verifier::external_body]
pub struct Reactor {
  inner: Rc<RefCell<LionReactor>>,
}

impl Reactor {
  #[verifier::external_body]
  pub fn new(reactor: LionReactor) -> (result: Self)
  {
  Reactor { inner: Rc::new(RefCell::new(reactor)) }
  }
}

} // end verus!

impl Reactor {
  pub(crate) fn from_shared(inner: Rc<RefCell<LionReactor>>) -> Self {
    Reactor { inner }
  }

  pub(crate) fn shared(&self) -> &Rc<RefCell<LionReactor>> {
    &self.inner
  }

  /// Only sleeps if `timeout` is not zero. If the clock is paused then, sets it forward to the
  /// next timer instead, unless something else happened. The next park wakes the timer.
  pub(crate) fn park(&mut self, timeout: Option<Duration>) {
    let mut reactor = self.inner.borrow_mut();
    let timeout = timeout.map(|d| d.into_reactor());
    let is_idle = timeout.is_none_or(|t| t.as_millis() > 0);
    let next = if is_idle && clock::advances_when_idle() { reactor.next_deadline() } else { None };
    let Some(deadline) = next else {
      reactor.park(timeout);
      return;
    };
    reactor.park(Some(lion_reactor::Duration::from_millis(0)));
    if !reactor.saw_events() {
      clock::advance_to(deadline.into_std());
    }
  }

  pub(crate) fn next_deadline(&mut self) -> Option<Instant> {
  self.inner.borrow_mut().next_deadline().map(Instant::from)
  }

  #[inline]
  pub(crate) fn flush_pending_deregister(&mut self) {
  let old = self.inner.borrow_mut().deregister_returned();
  drop(old);
  self.inner.borrow_mut().flush_pending_deregister();
  }
}
