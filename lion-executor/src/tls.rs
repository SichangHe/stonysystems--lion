#![cfg_attr(verus_keep_ghost, verus::trusted)]

use std::cell::Cell;
use std::mem::ManuallyDrop;
use std::thread::ThreadId;
use crate::types::TaskRef;
use vstd::prelude::Tracked;

thread_local! {
  pub(crate) static CURRENT_TASK: Cell<*const ()> = const { Cell::new(std::ptr::null()) };
  static THREAD_ID: ThreadId = std::thread::current().id();
}

/// Passes on the waker data of the task being polled, if there is one.
pub(crate) fn with_current_task<R>(f: impl FnOnce(*const ()) -> R) -> Option<R> {
  let data = CURRENT_TASK.get();
  // `with_task_context` borrows the task for as long as the pointer is set.
  (!data.is_null()).then(|| f(data))
}

/// The current task yields: it goes to the back of the queue after its poll.
pub fn defer_current() {
  with_current_task(|data| ManuallyDrop::new(unsafe { TaskRef::from_waker_data(data) }).wake_by_ref(Tracked::assume_new()))
    .expect("defer_current called outside of task context");
}

pub(crate) fn thread_id() -> ThreadId {
  THREAD_ID.with(|id| *id)
}
