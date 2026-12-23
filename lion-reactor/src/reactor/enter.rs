#![cfg_attr(verus_keep_ghost, verus::trusted)]
//! Which reactor the timers and sockets of this thread use. A thread may have several.

use crate::reactor::Reactor;
use std::cell::RefCell;
use std::mem::ManuallyDrop;
use std::rc::Rc;

type Shared = Option<Rc<RefCell<Reactor>>>;

thread_local! {
  /// Without a destructor, so that it still works while the thread ends. The last guard empties it.
  static CURRENT_REACTOR: ManuallyDrop<RefCell<Shared>> = const { ManuallyDrop::new(RefCell::new(None)) };
}

/// While it lives, its reactor is the current one. Must be dropped before those made earlier.
pub struct ReactorGuard {
  reactor: Shared,
  previous: Shared,
}

impl ReactorGuard {
  /// With `None`, there is no current reactor.
  pub fn new(reactor: Shared) -> Self {
    let previous = CURRENT_REACTOR.with(|current| current.replace(reactor.clone()));
    ReactorGuard { reactor, previous }
  }
}

fn is_same(a: &Shared, b: &Shared) -> bool {
  a.as_ref().map(Rc::as_ptr) == b.as_ref().map(Rc::as_ptr)
}

impl Drop for ReactorGuard {
  fn drop(&mut self) {
    let is_last = CURRENT_REACTOR.with(|current| is_same(&current.borrow(), &self.reactor));
    if is_last {
      // Dropped after the borrow: a reactor drops wakers, which may run any code.
      let _own = CURRENT_REACTOR.with(|current| current.replace(self.previous.take()));
    } else if !std::thread::panicking() {
      // A later guard will make this reactor the current one again.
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
  // A clone, so that it stays, whatever `f` does to guards.
  let reactor = CURRENT_REACTOR.with(|current| current.borrow().clone())?;
  let mut reactor = reactor.try_borrow_mut().ok()?;
  Some(f(&mut reactor))
}
