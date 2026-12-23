use lion_reactor::Reactor as LionReactor;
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
  pub(crate) fn shared(&self) -> &Rc<RefCell<LionReactor>> {
    &self.inner
  }

  pub(crate) fn park(&mut self, timeout: Option<Duration>) {
  self.inner.borrow_mut().park(timeout.map(|d| d.into_reactor()));
  }

  pub(crate) fn next_deadline(&mut self) -> Option<Instant> {
  self.inner.borrow_mut().next_deadline().map(Instant::from)
  }

  #[inline]
  pub(crate) fn flush_pending_deregister(&mut self) {
  self.inner.borrow_mut().flush_pending_deregister();
  }
}
