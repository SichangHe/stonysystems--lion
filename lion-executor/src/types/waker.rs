#![cfg_attr(verus_keep_ghost, verus::trusted)]

use std::mem::ManuallyDrop;
use std::task::{Context, RawWaker, RawWakerVTable, Waker};
use lion_reactor::InterruptHandle;
use vstd::prelude::*;
use vstd::thread::{IsThread, ThreadId};
use super::task::TaskRef;
use crate::collections::MpscSender;
use crate::tls;

verus! {

/// What waking a task needs to know about its executor. Shared by all tasks of
/// one executor. The receiving end of `cross_thread_tx` belongs to the executor, not to
/// this struct: otherwise a queued task would keep its own queue alive.
#[verifier::external_body]
pub struct WakeCtx {
  cross_thread_tx: MpscSender<TaskRef>,
  pub(crate) interrupt: InterruptHandle,
  thread_id: std::thread::ThreadId,
}

impl WakeCtx {
  /// The executor's thread.
  pub uninterp spec fn thread(&self) -> ThreadId;

  /// Whether the caller is on that thread. As `vstd::thread::thread_id`, with the ID cached.
  #[verifier::external_body]
  #[inline(always)]
  pub fn is_here(&self) -> (r: (bool, Tracked<IsThread>))
    ensures
      r.0 <==> r.1@@ == self.thread(),
  {
    (tls::thread_id() == self.thread_id, Tracked::assume_new())
  }

  /// Hands a wake over to the executor's thread and interrupts its park.
  #[verifier::external_body]
  pub fn send(&self, task: TaskRef) {
    self.cross_thread_tx.send(task);
    self.interrupt.wake();
  }
}

} // end verus!

impl WakeCtx {
  pub(crate) fn new(cross_thread_tx: MpscSender<TaskRef>, interrupt: InterruptHandle) -> Self {
    WakeCtx { cross_thread_tx, interrupt, thread_id: tls::thread_id() }
  }
}

/// A waker's data pointer is a `TaskRef`'s; each waker owns one reference.
struct TaskWaker<const FROM_REACTOR: bool>;

impl<const FROM_REACTOR: bool> TaskWaker<FROM_REACTOR> {
  const VTABLE: &'static RawWakerVTable =
    &RawWakerVTable::new(Self::clone, Self::wake, Self::wake_by_ref, Self::drop);

  unsafe fn clone(data: *const ()) -> RawWaker {
    let task = ManuallyDrop::new(unsafe { TaskRef::from_waker_data(data) });
    std::mem::forget(TaskRef::clone(&task));
    RawWaker::new(data, Self::VTABLE)
  }

  unsafe fn wake(data: *const ()) {
    unsafe { TaskRef::from_waker_data(data) }.wake(FROM_REACTOR);
  }

  unsafe fn wake_by_ref(data: *const ()) {
    ManuallyDrop::new(unsafe { TaskRef::from_waker_data(data) }).wake_by_ref(FROM_REACTOR);
  }

  unsafe fn drop(data: *const ()) {
    drop(unsafe { TaskRef::from_waker_data(data) });
  }
}

/// Runs `f` with `task` as the current task and with its waker. Both borrow `task`'s
/// reference, so that polling a task that stores no waker leaves the count alone.
pub(crate) fn with_task_context<R>(task: &TaskRef, f: impl FnOnce(&mut Context<'_>) -> R) -> R {
  /// Restores the previous current task, also when `f` panics.
  struct Restore(*const ());
  impl Drop for Restore {
    fn drop(&mut self) {
      tls::CURRENT_TASK.set(self.0);
    }
  }
  let data = task.raw() as *const ();
  let _restore = Restore(tls::CURRENT_TASK.replace(data));
  let raw = RawWaker::new(data, TaskWaker::<false>::VTABLE);
  let waker = ManuallyDrop::new(unsafe { Waker::from_raw(raw) });
  f(&mut Context::from_waker(&waker))
}

pub fn create_reactor_waker_for_current() -> Waker {
  let raw = tls::with_current_task(|data| unsafe { TaskWaker::<true>::clone(data) })
    .expect("create_reactor_waker_for_current called outside task context");
  unsafe { Waker::from_raw(raw) }
}
