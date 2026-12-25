use std::cell::RefCell;
use std::rc::Rc;
use lion_reactor::Reactor as LionReactor;
use super::{Duration, Instant};
use vstd::prelude::*;

verus! {

#[verifier::external_body]
pub struct Reactor {
  /// Shared with `current`, through which tasks use it. Nothing borrows it while a task runs.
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
  pub(crate) fn share(&self) -> Rc<RefCell<LionReactor>> {
    self.inner.clone()
  }

  pub(crate) fn park(&mut self, timeout: Option<Duration>) {
  self.inner.borrow_mut().park(timeout.map(|d| d.into_reactor()));
  }

  pub(crate) fn next_deadline(&mut self) -> Option<Instant> {
  self.inner.borrow_mut().next_deadline().map(Instant::from)
  }

  /// Also takes out the timers that other threads gave back before now.
  /// The last reference to a waker is dropped when nothing borrows the reactor: that can run any
  /// code, which may drop another timer.
  #[inline]
  pub(crate) fn flush_pending_deregister(&mut self) {
  let timers = self.inner.borrow().take_timers();
  for (id, timer) in timers {
    let _old = self.inner.borrow_mut().deregister_timer(id, timer);
  }
  loop {
    let old = self.inner.borrow_mut().flush_pending_deregister();
    if old.is_none() { return; }
  }
  }
}
