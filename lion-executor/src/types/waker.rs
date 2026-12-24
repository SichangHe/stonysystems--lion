//! A trial, without proofs: see `task`.

use std::mem::ManuallyDrop;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::Arc;
use std::task::{Context, RawWaker, RawWakerVTable, Waker};
use lion_reactor::InterruptHandle;
use super::queues::WokenQueue;
use super::task::TaskRef;
use super::task_raw::TaskHeader;
use crate::tls;

/// What waking a task needs to know about its executor. Shared by all tasks of
/// one executor.
pub struct WakeCtx {
  pub(crate) interrupt: InterruptHandle,
  thread_id: std::thread::ThreadId,
  /// By owner. There is one, but the wake looks it up as if there were more. Queued tasks keep this struct alive
  /// and it them, until `LiveTasks::shut_down` empties the queue.
  queues: [WokenQueue; 1],
  /// `block_on`'s own future was woken or yielded since its last poll. It is no task, so its
  /// wakes enter no queue; while this is set, the executor must not sleep.
  block_on_woken: AtomicBool,
}

impl WakeCtx {
  pub fn new(interrupt: InterruptHandle) -> Arc<Self> {
    Arc::new(WakeCtx {
      interrupt,
      thread_id: tls::thread_id(),
      queues: [WokenQueue::new()],
      block_on_woken: AtomicBool::new(false),
    })
  }

  #[inline(always)]
  pub fn queue(&self) -> &WokenQueue {
    &self.queues[0]
  }

  #[inline(always)]
  pub(super) fn queue_of(&self, owner: u32) -> &WokenQueue {
    &self.queues[owner as usize]
  }

  /// `block_on`'s future wants another poll.
  pub fn wake_block_on(&self) {
    // A swap, not a store: that would hide what an earlier waker wrote.
    self.block_on_woken.swap(true, Ordering::AcqRel);
    self.tell();
  }

  /// Whether `block_on`'s future was woken since the last call. What the waker wrote before is
  /// visible afterwards.
  pub fn take_block_on_woken(&self) -> bool {
    self.block_on_woken.swap(false, Ordering::AcqRel)
  }

  /// Whether the caller is on the worker's thread.
  #[inline(always)]
  pub(super) fn is_here(&self) -> bool {
    tls::thread_id() == self.thread_id
  }

  /// Ends the worker's sleep, unless this is its thread.
  pub fn tell(&self) {
    if tls::thread_id() != self.thread_id {
      self.interrupt.wake();
    }
  }
}

/// A waker's data pointer is a `TaskRef`'s; each waker owns one reference.
struct TaskWaker;

impl TaskWaker {
  const VTABLE: &'static RawWakerVTable =
    &RawWakerVTable::new(Self::clone, Self::wake, Self::wake_by_ref, Self::drop);

  unsafe fn clone(data: *const ()) -> RawWaker {
    let task = ManuallyDrop::new(TaskRef::from_raw(data as *mut TaskHeader));
    std::mem::forget(TaskRef::clone(&task));
    RawWaker::new(data, Self::VTABLE)
  }

  unsafe fn wake(data: *const ()) {
    TaskRef::from_raw(data as *mut TaskHeader).wake();
  }

  unsafe fn wake_by_ref(data: *const ()) {
    ManuallyDrop::new(TaskRef::from_raw(data as *mut TaskHeader)).wake_by_ref();
  }

  unsafe fn drop(data: *const ()) {
    drop(TaskRef::from_raw(data as *mut TaskHeader));
  }
}

/// Wakes `task`, and keeps its memory, but not its future.
pub(crate) fn waker_of(task: &TaskRef) -> Waker {
  // SAFETY: `clone` takes the data of a task that lives, and gives a new reference.
  unsafe { Waker::from_raw(TaskWaker::clone(task.raw() as *const ())) }
}

/// Runs `f` with `task` as the current task and with its waker. Both borrow `task`'s
/// reference, so that polling a task that stores no waker leaves the count alone.
pub(crate) fn with_task_context<R>(task: &TaskRef, f: impl FnOnce(&mut Context<'_>) -> R) -> R {
  /// Restores the previous current task, also when `f` panics.
  struct Restore(*const (), bool);
  impl Drop for Restore {
    fn drop(&mut self) {
      tls::CURRENT_TASK.set(self.0);
      tls::WOKE_ITSELF.set(self.1);
    }
  }
  let data = task.raw() as *const ();
  let _restore = Restore(tls::CURRENT_TASK.replace(data), tls::WOKE_ITSELF.replace(false));
  let raw = RawWaker::new(data, TaskWaker::VTABLE);
  let waker = ManuallyDrop::new(unsafe { Waker::from_raw(raw) });
  f(&mut Context::from_waker(&waker))
}
