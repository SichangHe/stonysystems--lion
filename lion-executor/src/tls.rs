#![cfg_attr(verus_keep_ghost, verus::trusted)]

use std::cell::{Cell, RefCell};
use std::mem::ManuallyDrop;
use std::ptr::NonNull;
use std::thread::ThreadId;
use crate::collections::VecDeque;
use crate::types::{TaskHeader, TaskRef, NOT_LIVE};

thread_local! {
  static REACTOR_READY_QUEUE: RefCell<VecDeque<TaskRef>> = RefCell::new(VecDeque::new());
  static TASK_READY_QUEUE: RefCell<VecDeque<TaskRef>> = RefCell::new(VecDeque::new());
  static DEFER_QUEUE: RefCell<VecDeque<TaskRef>> = RefCell::new(VecDeque::new());
  pub(crate) static CURRENT_TASK: Cell<Option<NonNull<TaskHeader>>> = const { Cell::new(None) };
  /// `block_on`'s own future was woken or deferred since its last poll. It is no task, so its
  /// wakes enter no queue; while this is set, the executor must not sleep.
  static BLOCK_ON_WOKEN: Cell<bool> = const { Cell::new(false) };
  static THREAD_ID: ThreadId = std::thread::current().id();
}

pub(crate) fn set_block_on_woken(v: bool) {
  BLOCK_ON_WOKEN.with(|c| c.set(v));
}

pub(crate) fn take_block_on_woken() -> bool {
  BLOCK_ON_WOKEN.with(|c| {
    let v = c.get();
    c.set(false);
    v
  })
}

pub(crate) fn push_ready(task: TaskRef, from_reactor: bool) {
  if task.live_idx.get() == NOT_LIVE {
    // `block_on`'s stand-in, or a finished task, for which the flag does no harm.
    set_block_on_woken(true);
  } else if !task.notified.replace(true) {
    let queue = if from_reactor { &REACTOR_READY_QUEUE } else { &TASK_READY_QUEUE };
    queue.with(|q| q.borrow_mut().push_back(task));
  }
}

pub(crate) fn push_deferred(task: TaskRef) {
  DEFER_QUEUE.with(|q| {
  q.borrow_mut().push_back(task);
  });
}


pub(crate) fn take_reactor_ready() -> VecDeque<TaskRef> {
  REACTOR_READY_QUEUE.with(|q| {
  std::mem::take(&mut *q.borrow_mut())
  })
}

pub(crate) fn take_task_ready() -> VecDeque<TaskRef> {
  TASK_READY_QUEUE.with(|q| {
  std::mem::take(&mut *q.borrow_mut())
  })
}

pub(crate) fn take_deferred() -> VecDeque<TaskRef> {
  DEFER_QUEUE.with(|q| {
  std::mem::take(&mut *q.borrow_mut())
  })
}

pub(crate) fn current_task() -> Option<TaskRef> {
  CURRENT_TASK.with(|c| c.get()).map(|ptr| {
    // Safety: `with_task_context` borrows the task for as long as the pointer is set.
    let task = ManuallyDrop::new(TaskRef { ptr });
    TaskRef::clone(&task)
  })
}

pub fn defer_current() {
  let task = current_task().expect("defer_current called outside of task context");
  if task.live_idx.get() == NOT_LIVE {
    set_block_on_woken(true);
  } else {
    push_deferred(task);
  }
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
