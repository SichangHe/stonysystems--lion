#![cfg_attr(verus_keep_ghost, verus::trusted)]
//! Which reactor the timers and sockets of this thread use. A thread may have several.

use crate::reactor::Reactor;
use std::cell::RefCell;
use std::mem::ManuallyDrop;
use std::rc::Rc;

type Shared = Option<Rc<RefCell<Reactor>>>;

thread_local! {
  /// Without a destructor, so that it still works while the thread ends.
  static CURRENT_REACTOR: ManuallyDrop<RefCell<Shared>> = const { ManuallyDrop::new(RefCell::new(None)) };
}

/// Makes this reactor the current one, or none. It stays alive until another call.
pub fn set_current_reactor(reactor: Shared) {
  // Dropped after the borrow: a reactor drops wakers, which may run any code.
  let _previous = CURRENT_REACTOR.with(|current| current.replace(reactor));
}

/// `None` without a current reactor, or while it is in use: a waker that is not Lion's own may
/// run inside `park`, and cannot use the reactor then.
pub(crate) fn with_current_reactor<F, R>(f: F) -> Option<R>
where
  F: FnOnce(&mut Reactor) -> R,
{
  // A clone, so that it stays, whatever `f` does.
  let reactor = CURRENT_REACTOR.with(|current| current.borrow().clone())?;
  let mut reactor = reactor.try_borrow_mut().ok()?;
  Some(f(&mut reactor))
}

/// Makes a reactor the current one until it is dropped.
#[cfg(test)]
pub(crate) struct ReactorGuard {
  previous: Shared,
}

#[cfg(test)]
impl ReactorGuard {
  pub(crate) fn new(reactor: &Rc<RefCell<Reactor>>) -> Self {
    let previous = CURRENT_REACTOR.with(|current| current.borrow().clone());
    set_current_reactor(Some(reactor.clone()));
    ReactorGuard { previous }
  }
}

#[cfg(test)]
impl Drop for ReactorGuard {
  fn drop(&mut self) {
    set_current_reactor(self.previous.take());
  }
}
