#![cfg_attr(verus_keep_ghost, verus::trusted)]

use std::mem::ManuallyDrop;
use std::task::{Context, RawWaker, RawWakerVTable, Waker};
use lion_reactor::InterruptHandle;
use vstd::cell::pcell::PCell;
use vstd::prelude::*;
use vstd::thread::{IsThread, ThreadId};
use super::task::{TaskRef, Ticket};
use crate::collections::{MpscSender, VecDeque};
use crate::tls;

verus! {

/// Where a woken task waits until its executor looks for wakes.
#[derive(Clone, Copy)]
pub enum WakeQueue {
  Task,
  Reactor,
  /// Tasks that yielded, to run after the others.
  Deferred,
}

/// What waking a task needs to know about its executor. Shared by all tasks of
/// one executor. The receiving end of `cross_thread_tx` belongs to the executor, not to
/// this struct: otherwise a queued task would keep its own queue alive.
#[verifier::external_body]
pub struct WakeCtx {
  cross_thread_tx: MpscSender<TaskRef>,
  pub(crate) interrupt: InterruptHandle,
  thread_id: std::thread::ThreadId,
  /// By `WakeQueue`. Only `thread_id` may use these cells. Queued tasks keep this struct
  /// alive and it them, until `Executor::shut_down` empties the queues.
  queues: [PCell<VecDeque<Ticket>>; 3],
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

  #[inline(always)]
  pub fn has_woken(&self, queue: WakeQueue) -> bool {
    self.n_woken(queue) > 0
  }

  #[verifier::external_body]
  #[inline(always)]
  pub fn n_woken(&self, queue: WakeQueue) -> usize {
    self.queues[queue as usize].borrow(Tracked::assume_new()).len()
  }

  #[verifier::external_body]
  #[inline(always)]
  pub fn pop_woken(&self, queue: WakeQueue) -> Option<Ticket> {
    self.queues[queue as usize].borrow_mut(Tracked::assume_new()).pop_front()
  }

  /// Takes the queues' memory out too, which a `PCell` does not free.
  #[verifier::external_body]
  pub fn clear_woken(&self) {
    for queue in &self.queues {
      drop(queue.replace(Tracked::assume_new(), VecDeque::new()));
    }
  }

  /// Hands a wake over to the executor's thread and interrupts its park.
  #[verifier::external_body]
  pub fn send(&self, task: TaskRef) {
    self.cross_thread_tx.send(task);
    self.interrupt.wake();
  }
}

/// Queues a woken task with its executor, whose thread this must be.
#[verifier::external_body]
#[inline(always)]
pub(super) fn push_woken(ticket: Ticket, queue: WakeQueue) {
  // The ticket keeps the context alive, also from inside the queue.
  let ctx = std::sync::Arc::as_ptr(ticket.ctx());
  let queue = unsafe { &(*ctx).queues[queue as usize] };
  queue.borrow_mut(Tracked::assume_new()).push_back(ticket);
}

} // end verus!

impl WakeCtx {
  pub(crate) fn new(cross_thread_tx: MpscSender<TaskRef>, interrupt: InterruptHandle) -> Self {
    let queues = std::array::from_fn(|_| PCell::new(VecDeque::new()).0);
    WakeCtx { cross_thread_tx, interrupt, thread_id: tls::thread_id(), queues }
  }
}

/// A waker's data pointer is a `TaskRef`'s; each waker owns one reference.
struct TaskWaker<const FROM_REACTOR: bool>;

impl<const FROM_REACTOR: bool> TaskWaker<FROM_REACTOR> {
  const QUEUE: WakeQueue = if FROM_REACTOR { WakeQueue::Reactor } else { WakeQueue::Task };
  const VTABLE: &'static RawWakerVTable =
    &RawWakerVTable::new(Self::clone, Self::wake, Self::wake_by_ref, Self::drop);

  unsafe fn clone(data: *const ()) -> RawWaker {
    let task = ManuallyDrop::new(unsafe { TaskRef::from_waker_data(data) });
    std::mem::forget(TaskRef::clone(&task));
    RawWaker::new(data, Self::VTABLE)
  }

  unsafe fn wake(data: *const ()) {
    unsafe { TaskRef::from_waker_data(data) }.wake(Self::QUEUE);
  }

  unsafe fn wake_by_ref(data: *const ()) {
    ManuallyDrop::new(unsafe { TaskRef::from_waker_data(data) }).wake_by_ref(Self::QUEUE);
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
