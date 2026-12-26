//! Which runtime `spawn`, timers and sockets of this thread use: that of the innermost `block_on`, or, outside
//! of any, the latest one that was built here and still lives.

use lion_reactor::{set_current_reactor, Reactor};
use std::cell::RefCell;
use std::mem::ManuallyDrop;
use std::rc::Rc;
use std::sync::Arc;
use crate::handle::InnerHandle;
use crate::workers::{ExecutorHandle, Workers};

#[derive(Clone)]
pub(crate) struct Entry {
  /// Of `spawn`.
  pub(crate) handle: ExecutorHandle,
  /// Of `spawn_local`: the runtime's own queue, which this thread empties.
  pub(crate) here: InnerHandle,
  /// If this thread is a worker, all of its runtime.
  pub(crate) worker_of: Option<Arc<Workers>>,
  pub(crate) reactor: Rc<RefCell<Reactor>>,
}

impl Entry {
  pub(crate) fn is_worker(&self) -> bool {
    self.worker_of.is_some()
  }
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

pub(crate) fn with_current<R>(f: impl FnOnce(Option<&Entry>) -> R) -> R {
  ENTRIES.with(|entries| f(entries.borrow().current()))
}

/// Whether this thread is inside `block_on`, also in a task, or drops a runtime.
pub fn is_inside_block_on() -> bool {
  ENTRIES.with(|entries| !entries.borrow().running.is_empty())
}

thread_local! {
  /// See `WorksFor`.
  static WORKS_FOR: RefCell<WorksFor> = const { RefCell::new(WorksFor(None)) };
}

/// The runtime for which a thread works that runs none itself, as in `spawn_blocking` and `block_in_place`.
#[derive(Clone)]
pub struct WorksFor(Option<ExecutorHandle>);

impl WorksFor {
  /// The same as for this thread, if any.
  pub fn here() -> Self {
    WorksFor(ExecutorHandle::try_current().ok())
  }

  /// To be called on the thread that works for it, which does so while `f` runs.
  pub fn run<R>(self, f: impl FnOnce() -> R) -> R {
    WORKS_FOR.set(self);
    let result = f();
    // Only to free it: whoever uses the thread next, sets it. So a panic may skip this.
    WORKS_FOR.set(WorksFor(None));
    result
  }
}

/// This thread is neither in `block_on` nor in a task, `spawn_blocking` or `block_in_place`.
#[derive(Debug)]
pub struct TryCurrentError(());

impl std::fmt::Display for TryCurrentError {
  fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    f.write_str("there is no Lion runtime here: call this in `block_on`, a task, `spawn_blocking` or `block_in_place`")
  }
}

impl std::error::Error for TryCurrentError {}

impl std::fmt::Debug for ExecutorHandle {
  fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    f.debug_struct("Handle").finish_non_exhaustive()
  }
}

impl ExecutorHandle {
  /// Of the runtime that runs the caller, or for which this thread works.
  ///
  /// # Panics
  ///
  /// If there is none. A thread that the program starts itself must be given a handle.
  #[track_caller]
  pub fn current() -> Self {
    Self::try_current().unwrap_or_else(|e| panic!("{e}"))
  }

  pub fn try_current() -> Result<Self, TryCurrentError> {
    let running = ENTRIES.with(|entries| entries.borrow().running.last().cloned());
    match running {
      Some(Entry { worker_of: Some(workers), .. }) => Ok(ExecutorHandle::in_turn(workers)),
      Some(entry) => Ok(entry.handle),
      None => WORKS_FOR.try_with(|works_for| works_for.borrow().0.clone()).ok().flatten().ok_or(TryCurrentError(())),
    }
  }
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
  pub(crate) fn new(entry: Entry) -> Self {
    change(|entries| entries.built.push(entry.clone()));
    Built(entry)
  }

  /// Never the current one outside of its `block_on`.
  pub(crate) fn unlisted(entry: Entry) -> Self {
    Built(entry)
  }

  pub(crate) fn entry(&self) -> &Entry {
    &self.0
  }

  /// Until the guard is dropped, this runtime is the current one.
  pub(crate) fn enter(&self) -> Entered<'_> {
    self.enter_for(self.0.handle.clone())
  }

  /// As `enter`, but `spawn` uses `handle`.
  pub(crate) fn enter_for(&self, handle: ExecutorHandle) -> Entered<'_> {
    change(|entries| entries.running.push(Entry { handle, ..self.0.clone() }));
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
    let worker = &self.0.here.worker;
    change(|entries| entries.built.retain(|entry| !entry.here.worker.is_same(worker)));
  }
}
