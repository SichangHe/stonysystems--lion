#![cfg_attr(verus_keep_ghost, verus::trusted)]

use std::cell::Cell;
use std::mem::ManuallyDrop;
use std::thread::ThreadId;
use crate::types::TaskRef;
use vstd::prelude::*;

thread_local! {
  pub(crate) static CURRENT_TASK: Cell<*const ()> = const { Cell::new(std::ptr::null()) };
  /// `block_on`'s own future was woken or deferred since its last poll. It is no task, so its
  /// wakes enter no queue; while this is set, the executor must not sleep.
  static BLOCK_ON_WOKEN: Cell<bool> = const { Cell::new(false) };
  static THREAD_ID: ThreadId = std::thread::current().id();
}

pub(crate) fn take_block_on_woken() -> bool {
  BLOCK_ON_WOKEN.with(|c| {
    let v = c.get();
    c.set(false);
    v
  })
}

verus! {

#[verifier::external_body]
pub(crate) fn set_block_on_woken(v: bool)
  opens_invariants none
  no_unwind
{
  BLOCK_ON_WOKEN.with(|c| c.set(v));
}

} // end verus!

/// Passes on the waker data of the task being polled, if there is one.
pub(crate) fn with_current_task<R>(f: impl FnOnce(*const ()) -> R) -> Option<R> {
  let data = CURRENT_TASK.get();
  // `with_task_context` borrows the task for as long as the pointer is set.
  (!data.is_null()).then(|| f(data))
}

pub fn defer_current() {
  with_current_task(|data| ManuallyDrop::new(unsafe { TaskRef::from_waker_data(data) }).defer())
    .expect("defer_current called outside of task context");
}

pub(crate) fn thread_id() -> ThreadId {
  THREAD_ID.with(|id| *id)
}

/// Whether this is the own waker of the task being polled.
pub fn is_own_waker(waker: &std::task::Waker) -> bool {
  with_current_task(|data| data == waker.data()).unwrap_or(false)
}

/// Whether this thread may block: no runtime polls anything here.
pub fn may_block() -> bool {
  CURRENT_TASK.get().is_null()
}
