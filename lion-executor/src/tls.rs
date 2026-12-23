#![cfg_attr(verus_keep_ghost, verus::trusted)]

use std::cell::Cell;
use std::mem::ManuallyDrop;
use std::task::Context;
use std::thread::ThreadId;
use crate::types::TaskRef;
use vstd::prelude::*;

thread_local! {
  /// Null, or the waker data of a task that a `TaskContext` borrows. Trusted, since Verus has no
  /// specs for thread-locals.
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
  // `TaskContext` borrows the task for as long as the pointer is set.
  (!data.is_null()).then(|| f(data))
}

/// Whether a runtime is polling something on this thread, which must then not block.
pub fn is_in_task() -> bool {
  with_current_task(|_| ()).is_some()
}

/// Has the current task polled again after the others. If `cx` is not the task's own, wakes `cx`.
pub fn defer(cx: &Context<'_>) {
  let own = with_current_task(|data| {
    // SAFETY: the current task's data.
    let task = || ManuallyDrop::new(unsafe { TaskRef::from_waker_data(data) });
    (cx.waker().data() == data).then(|| { task().defer(); })
  });
  if own.flatten().is_none() {
    cx.waker().wake_by_ref();
  }
}

pub(crate) fn thread_id() -> ThreadId {
  THREAD_ID.with(|id| *id)
}
