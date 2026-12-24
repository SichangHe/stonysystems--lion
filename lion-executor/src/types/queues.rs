//! A trial, without proofs. The queue of one worker, and the lock that also guards the flags of
//! its tasks and its live task list: see `task`.

use std::collections::VecDeque;
use std::sync::{Mutex, MutexGuard};
use super::task::NewTask;
use super::task_raw::{TaskHeader, NEW};

pub struct WokenQueue {
  inner: Mutex<Waiting>,
}

pub struct Waiting {
  /// The live task list has them too, and its reference. A new task is only here, and brings its own.
  pub(super) tasks: VecDeque<*mut TaskHeader>,
  pub(super) closed: bool,
}

// SAFETY: the pointers stand for `TaskRef`s, which are `Send`.
unsafe impl Send for Waiting {}

impl WokenQueue {
  pub fn new() -> Self {
    WokenQueue { inner: Mutex::new(Waiting { tasks: VecDeque::new(), closed: false }) }
  }

  /// No waker, destructor or future may run while it is held.
  #[inline(always)]
  pub fn lock(&self) -> MutexGuard<'_, Waiting> {
    self.inner.lock().unwrap_or_else(|e| e.into_inner())
  }

  /// Puts a new task at the back. Gives it back if the executor is gone.
  pub fn push_new(&self, new: NewTask) -> Result<(), NewTask> {
    let mut waiting = self.lock();
    if waiting.closed {
      drop(waiting);
      return Err(new);
    }
    let ptr = new.into_raw();
    // SAFETY: the queue has the task now.
    debug_assert!(unsafe { *(*ptr).flags.get() } == NEW);
    waiting.tasks.push_back(ptr);
    Ok(())
  }
}
