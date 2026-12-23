#![cfg_attr(verus_keep_ghost, verus::trusted)]
//! Which reactor the timers and sockets of this thread use. A thread may have several.

use crate::reactor::Reactor;
use std::cell::{Cell, RefCell};
use std::mem::ManuallyDrop;
use std::ptr::null;
use std::rc::Rc;

thread_local! {
  /// Null, or from the `Rc` in a `ReactorGuard` that was not dropped.
  static CURRENT_REACTOR: Cell<*const RefCell<Reactor>> = const { Cell::new(null()) };
}

/// While it lives, its reactor is the current one. Must be dropped before those made earlier.
pub struct ReactorGuard {
  reactor: Option<Rc<RefCell<Reactor>>>,
  previous: *const RefCell<Reactor>,
}

impl ReactorGuard {
  /// With `None`, there is no current reactor.
  pub fn new(reactor: Option<Rc<RefCell<Reactor>>>) -> Self {
    let previous = CURRENT_REACTOR.replace(as_ptr(&reactor));
    ReactorGuard { reactor, previous }
  }
}

fn as_ptr(reactor: &Option<Rc<RefCell<Reactor>>>) -> *const RefCell<Reactor> {
  reactor.as_ref().map_or(null(), Rc::as_ptr)
}

impl Drop for ReactorGuard {
  fn drop(&mut self) {
    if CURRENT_REACTOR.get() == as_ptr(&self.reactor) {
      CURRENT_REACTOR.set(self.previous);
      return;
    }
    // A later guard will make this reactor the current one again: it must never go away.
    std::mem::forget(self.reactor.take());
    if !std::thread::panicking() {
      panic!("guards of entered runtimes must be dropped in the reverse order");
    }
  }
}

/// `None` without a current reactor, or while it is in use: a waker that is not Lion's own may
/// run inside `park`, and cannot use the reactor then.
pub(crate) fn with_current_reactor<F, R>(f: F) -> Option<R>
where
  F: FnOnce(&mut Reactor) -> R,
{
  let ptr = CURRENT_REACTOR.get();
  if ptr.is_null() {
    return None;
  }
  // SAFETY: a guard has an `Rc` with this address. This one stays, whatever `f` does to guards.
  let reactor = Rc::clone(&ManuallyDrop::new(unsafe { Rc::from_raw(ptr) }));
  let mut reactor = reactor.try_borrow_mut().ok()?;
  Some(f(&mut reactor))
}
