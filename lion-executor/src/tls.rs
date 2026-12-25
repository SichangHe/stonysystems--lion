#![cfg_attr(verus_keep_ghost, verus::trusted)]

use std::cell::Cell;
use std::thread::ThreadId;
use crate::types::table::Table;

thread_local! {
  pub(crate) static CURRENT_TASK: Cell<*const ()> = const { Cell::new(std::ptr::null()) };
  /// TRIAL. The table of the runtime whose worker this thread is now, and the worker's number.
  static WORKER_HERE: Cell<(*const Table, u16)> = const { Cell::new((std::ptr::null(), 0)) };
  static THREAD_ID: ThreadId = std::thread::current().id();
}

/// Passes on the waker data of the task being polled, if there is one.
pub(crate) fn with_current_task<R>(f: impl FnOnce(*const ()) -> R) -> Option<R> {
  let data = CURRENT_TASK.get();
  // `with_task_context` borrows the task for as long as the pointer is set.
  (!data.is_null()).then(|| f(data))
}

/// Whether this is the own waker of the task being polled, and not one that a combinator or the user made. Its
/// clone, wake and destructor run no code of the user, and do not panic.
pub fn is_own_waker(waker: &std::task::Waker) -> bool {
  with_current_task(|data| data == waker.data()).unwrap_or(false)
}

/// Whether this thread may block: no runtime polls anything here. Also true in destructors that run as a `Runtime`
/// is dropped or as `block_on` returns, and in a foreign waker inside a park. Whoever waits there for a task of this
/// thread waits for ever.
pub fn may_block() -> bool {
  CURRENT_TASK.get().is_null()
}

pub(crate) fn thread_id() -> ThreadId {
  THREAD_ID.with(|id| *id)
}

/// TRIAL. The number of the worker on this thread, if it is one of the runtime with this table.
#[inline(always)]
pub(crate) fn worker_here(table: &Table) -> Option<u16> {
  let (here, worker) = WORKER_HERE.get();
  std::ptr::eq(here, table).then_some(worker)
}

pub(crate) fn no_worker_here() {
  set_worker_here(std::ptr::null(), 0);
}

pub(crate) fn set_worker_here(table: *const Table, worker: u16) {
  WORKER_HERE.set((table, worker));
}
