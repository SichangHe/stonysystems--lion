#![cfg_attr(verus_keep_ghost, verus::trusted)]

use std::mem::ManuallyDrop;
use std::ptr::NonNull;
use std::task::{Context, RawWaker, RawWakerVTable, Waker};
use std::thread::ThreadId;
use lion_reactor::InterruptHandle;
use super::task::{TaskHeader, TaskRef};
use crate::collections::MpscSender;
use crate::tls;

/// What waking a task needs to know about its executor. Shared by all tasks of
/// one executor, and its address identifies that executor. The receiving end of
/// `cross_thread_tx` belongs to the executor, not to this struct: otherwise a queued
/// task would keep its own queue alive.
pub struct WakeCtx {
  pub(crate) cross_thread_tx: MpscSender<TaskRef>,
  pub(crate) interrupt: InterruptHandle,
  pub(crate) thread_id: ThreadId,
}

/// A waker's data pointer is a `TaskRef`'s; each waker owns one reference.
struct TaskWaker<const FROM_REACTOR: bool>;

impl<const FROM_REACTOR: bool> TaskWaker<FROM_REACTOR> {
  const VTABLE: &'static RawWakerVTable =
    &RawWakerVTable::new(Self::clone, Self::wake, Self::wake_by_ref, Self::drop);

  /// Takes over the reference in `data`.
  unsafe fn task(data: *const ()) -> TaskRef {
    TaskRef { ptr: unsafe { NonNull::new_unchecked(data as *mut TaskHeader) } }
  }

  unsafe fn clone(data: *const ()) -> RawWaker {
    let task = ManuallyDrop::new(unsafe { Self::task(data) });
    std::mem::forget(TaskRef::clone(&task));
    RawWaker::new(data, Self::VTABLE)
  }

  /// Same-thread wakes go straight to this thread's ready queue. Only the owner thread
  /// may touch the notified flag, so other threads go through the channel.
  unsafe fn wake(data: *const ()) {
    let task = unsafe { Self::task(data) };
    if tls::thread_id() == task.ctx.thread_id {
      tls::push_ready(task, FROM_REACTOR);
    } else {
      // Keep `task`, and through it `ctx`, alive until the interrupt is sent.
      task.ctx.cross_thread_tx.send(task.clone());
      task.ctx.interrupt.wake();
    }
  }

  unsafe fn wake_by_ref(data: *const ()) {
    unsafe {
      Self::clone(data);
      Self::wake(data);
    }
  }

  unsafe fn drop(data: *const ()) {
    drop(unsafe { Self::task(data) });
  }
}

/// Runs `f` with `task` as the current task and with its waker. Both borrow `task`'s
/// reference, so that polling a task that stores no waker leaves the count alone.
pub(crate) fn with_task_context<R>(task: &TaskRef, f: impl FnOnce(&mut Context<'_>) -> R) -> R {
  /// Restores the previous current task, also when `f` panics.
  struct Restore(Option<NonNull<TaskHeader>>);
  impl Drop for Restore {
    fn drop(&mut self) {
      tls::CURRENT_TASK.set(self.0);
    }
  }
  let _restore = Restore(tls::CURRENT_TASK.replace(Some(task.ptr)));
  let raw = RawWaker::new(task.ptr.as_ptr() as *const (), TaskWaker::<false>::VTABLE);
  let waker = ManuallyDrop::new(unsafe { Waker::from_raw(raw) });
  f(&mut Context::from_waker(&waker))
}

pub fn create_reactor_waker_for_current() -> Waker {
  let task = ManuallyDrop::new(
    tls::current_task().expect("create_reactor_waker_for_current called outside task context"),
  );
  let raw = RawWaker::new(task.ptr.as_ptr() as *const (), TaskWaker::<true>::VTABLE);
  unsafe { Waker::from_raw(raw) }
}
