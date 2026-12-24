//! Which runtime `spawn`, timers and sockets of this thread use: that of the innermost `block_on`, or, outside
//! of any, the latest one that was built here and still lives.

use lion_reactor::{set_current_reactor, Reactor};
use std::cell::RefCell;
use std::mem::ManuallyDrop;
use std::rc::Rc;
use std::sync::Arc;
use crate::ExecutorHandle;

#[derive(Clone)]
struct Entry {
  handle: ExecutorHandle,
  reactor: Rc<RefCell<Reactor>>,
}

struct Entries {
  /// Those in `block_on`, or being dropped. The innermost is last.
  running: Vec<Entry>,
  /// All that live, in the order in which they were built.
  built: Vec<Entry>,
}

impl Entries {
  const EMPTY: Self = Entries { running: Vec::new(), built: Vec::new() };

  fn current(&self) -> Option<&Entry> {
    self.running.last().or(self.built.last())
  }
}

thread_local! {
  /// Without a destructor, so that it still works in those of other thread-locals. `change` frees it.
  static ENTRIES: ManuallyDrop<RefCell<Entries>> = const { ManuallyDrop::new(RefCell::new(Entries::EMPTY)) };
}

pub(crate) fn with_handle<R>(f: impl FnOnce(Option<&ExecutorHandle>) -> R) -> R {
  ENTRIES.with(|entries| f(entries.borrow().current().map(|entry| &entry.handle)))
}

/// Changes the entries, and the current reactor with them.
fn change(f: impl FnOnce(&mut Entries)) {
  let reactor = ENTRIES.with(|entries| {
    let mut entries = entries.borrow_mut();
    f(&mut entries);
    if entries.current().is_none() {
      *entries = Entries::EMPTY;
    }
    entries.current().map(|entry| entry.reactor.clone())
  });
  set_current_reactor(reactor);
}

/// A runtime keeps this as long as it lives.
pub(crate) struct Built(Entry);

impl Built {
  pub(crate) fn new(handle: ExecutorHandle, reactor: Rc<RefCell<Reactor>>) -> Self {
    let entry = Entry { handle, reactor };
    change(|entries| entries.built.push(entry.clone()));
    Built(entry)
  }

  pub(crate) fn reactor(&self) -> &Rc<RefCell<Reactor>> {
    &self.0.reactor
  }

  /// Until the guard is dropped, this runtime is the current one.
  pub(crate) fn enter(&self) -> Entered<'_> {
    change(|entries| entries.running.push(self.0.clone()));
    Entered(self)
  }
}

pub(crate) struct Entered<'a>(&'a Built);

impl Drop for Entered<'_> {
  fn drop(&mut self) {
    change(|entries| drop(entries.running.pop()));
  }
}

impl Drop for Built {
  fn drop(&mut self) {
    let ctx = &self.0.handle.inner.ctx;
    change(|entries| entries.built.retain(|entry| !Arc::ptr_eq(&entry.handle.inner.ctx, ctx)));
  }
}
