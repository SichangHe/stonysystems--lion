#![cfg_attr(verus_keep_ghost, verus::trusted)]

use std::cell::{Cell, RefCell};
use std::mem::ManuallyDrop;
use std::thread::ThreadId;
use crate::collections::VecDeque;
use crate::types::{TaskRef, Ticket};
use vstd::prelude::*;

thread_local! {
  static REACTOR_READY_QUEUE: RefCell<VecDeque<Ticket>> = RefCell::new(VecDeque::new());
  static TASK_READY_QUEUE: RefCell<VecDeque<Ticket>> = RefCell::new(VecDeque::new());
  static DEFER_QUEUE: RefCell<VecDeque<Ticket>> = RefCell::new(VecDeque::new());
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

/// Queues a woken task on this thread.
#[verifier::external_body]
pub(crate) fn push_ready(ticket: Ticket, from_reactor: bool) {
  let queue = if from_reactor { &REACTOR_READY_QUEUE } else { &TASK_READY_QUEUE };
  queue.with(|q| q.borrow_mut().push_back(ticket));
}

/// Queues a task that yielded, to run after the others.
#[verifier::external_body]
pub(crate) fn push_deferred(ticket: Ticket) {
  DEFER_QUEUE.with(|q| q.borrow_mut().push_back(ticket));
}

#[verifier::external_body]
pub(crate) fn set_block_on_woken(v: bool)
  opens_invariants none
  no_unwind
{
  BLOCK_ON_WOKEN.with(|c| c.set(v));
}

} // end verus!

pub(crate) fn take_reactor_ready() -> VecDeque<Ticket> {
  REACTOR_READY_QUEUE.with(|q| {
  std::mem::take(&mut *q.borrow_mut())
  })
}

pub(crate) fn take_task_ready() -> VecDeque<Ticket> {
  TASK_READY_QUEUE.with(|q| {
  std::mem::take(&mut *q.borrow_mut())
  })
}

pub(crate) fn take_deferred() -> VecDeque<Ticket> {
  DEFER_QUEUE.with(|q| {
  std::mem::take(&mut *q.borrow_mut())
  })
}

/// Passes on the waker data of the task being polled, if there is one.
pub(crate) fn with_current_task<R>(f: impl FnOnce(*const ()) -> R) -> Option<R> {
  let data = CURRENT_TASK.get();
  // `with_task_context` borrows the task for as long as the pointer is set.
  (!data.is_null()).then(|| f(data))
}

pub fn defer_current() {
  with_current_task(|data| ManuallyDrop::new(unsafe { TaskRef::from_waker_data(data) }).defer())
    .expect("defer_current called outside of task context")
}

pub(crate) fn has_deferred() -> bool {
  DEFER_QUEUE.with(|q| !q.borrow().is_empty())
}

pub(crate) fn has_reactor_ready() -> bool {
  REACTOR_READY_QUEUE.with(|q| !q.borrow().is_empty())
}

pub(crate) fn has_task_ready() -> bool {
  TASK_READY_QUEUE.with(|q| !q.borrow().is_empty())
}

pub(crate) fn thread_id() -> ThreadId {
  THREAD_ID.with(|id| *id)
}
