#![cfg_attr(verus_keep_ghost, verus::trusted)]

use std::cell::Cell;
use std::mem::ManuallyDrop;
use std::task::Context;
use std::thread::ThreadId;
use crate::stealing;
use crate::types::TaskRef;
use vstd::prelude::*;

thread_local! {
  /// Null, or the waker data of a task that a `TaskContext` borrows. Trusted, since Verus has no
  /// specs for thread-locals.
  pub(crate) static CURRENT_TASK: Cell<*const ()> = const { Cell::new(std::ptr::null()) };
  /// `block_on`'s own future was woken or deferred since its last poll. It is no task, so its
  /// wakes enter no queue; while this is set, the executor must not sleep.
  static BLOCK_ON_WOKEN: Cell<bool> = const { Cell::new(false) };
  /// The ID of a task that is not named by its address, after that address.
  static NAMED_TASK: Cell<(*const (), usize)> = const { Cell::new((std::ptr::null(), 0)) };
  /// What this thread was polling when it called `block_in_place`: `CURRENT_TASK` and the poll of a
  /// `StealingRuntime`.
  static IN_PLACE: Cell<(*const (), *const ())> = const { Cell::new((std::ptr::null(), std::ptr::null())) };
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

/// Restores the outer name when dropped.
pub(crate) struct Name((*const (), usize));

impl Drop for Name {
  fn drop(&mut self) {
    NAMED_TASK.set(self.0);
  }
}

pub(crate) fn name_current_task(id: usize) -> Name {
  Name(NAMED_TASK.replace((CURRENT_TASK.get(), id)))
}

/// The current task's ID, if there is a task.
pub(crate) fn current_task_id() -> Option<usize> {
  with_current_task(|data| {
    // Another task's, if this one runs in a `block_on` inside that one.
    let (named, id) = NAMED_TASK.get();
    if named == data { id } else { data as usize }
  })
  .or_else(stealing::current_task_id)
}

/// Whether this thread may block: no runtime polls anything here, or it is inside `block_in_place`.
pub fn may_block() -> bool {
  let task = CURRENT_TASK.get();
  (task.is_null() || task == IN_PLACE.get().0) && stealing_poll_may_block()
}

/// As `may_block`, but only looks for a poll of a `StealingRuntime`.
pub(crate) fn stealing_poll_may_block() -> bool {
  let poll = stealing::current_poll();
  poll.is_null() || poll == IN_PLACE.get().1
}

pub(crate) fn block_in_place<R>(f: impl FnOnce() -> R) -> R {
  /// Also when `f` panics.
  struct Restore((*const (), *const ()));
  impl Drop for Restore {
    fn drop(&mut self) {
      IN_PLACE.set(self.0);
    }
  }
  let _restore = Restore(IN_PLACE.replace((CURRENT_TASK.get(), stealing::current_poll())));
  f()
}

/// Has the current task polled again after the others. If `cx` is not the task's own, wakes `cx`.
pub fn defer(cx: &Context<'_>) {
  let own = with_current_task(|data| {
    // SAFETY: the current task's data.
    let task = || ManuallyDrop::new(unsafe { TaskRef::from_waker_data(data) });
    (cx.waker().data() == data).then(|| { task().defer(); })
  });
  if own.flatten().is_none() && !stealing::yield_current(cx) {
    cx.waker().wake_by_ref();
  }
}

pub(crate) fn thread_id() -> ThreadId {
  THREAD_ID.with(|id| *id)
}
