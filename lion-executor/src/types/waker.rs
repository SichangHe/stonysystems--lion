#![cfg_attr(verus_keep_ghost, verus::trusted)]

use std::mem::ManuallyDrop;
use std::task::{Context, RawWaker, RawWakerVTable, Waker};
use lion_reactor::InterruptHandle;
use std::sync::Arc;
use vstd::cell::CellId;
use vstd::prelude::*;
use vstd::resource::Loc;
use vstd::thread::{thread_id, IsThread, ThreadId};
use super::queues::{ExecutorTokens, QueueIds, WokenKey, WokenQueue};
use super::task::TaskRef;
use super::task_state::{TaskSet, WakeNoted};
use crate::collections::MpscSender;
use crate::tls;

verus! {

/// Where a woken task waits for its next poll.
#[derive(Clone, Copy)]
pub enum WakeQueue {
  /// In polling order. New tasks join it too.
  Local,
  /// Tasks that yielded. They join the local queue when the next tick begins.
  Deferred,
}

/// What the proofs know about a `WakeCtx`: the executor's thread and its `TaskSet`s.
pub ghost struct CtxIds {
  pub thread: ThreadId,
  /// The set of its `LiveTasks`.
  pub live: Loc,
  /// A second set of the same tasks, whose members go with the tickets.
  pub members: Loc,
  /// The set that lists the ticket of the task being polled.
  pub turn: Loc,
  pub local: QueueIds,
  pub deferred: QueueIds,
}

impl CtxIds {
  pub open spec fn woken(self, queue: WakeQueue) -> WokenKey {
    let queue = match queue {
      WakeQueue::Local => self.local,
      WakeQueue::Deferred => self.deferred,
    };
    WokenKey { queue, live: self.live, members: self.members, turn: self.turn, thread: self.thread }
  }

  pub open spec fn has_queue(self, set: Loc) -> bool {
    set == self.turn || exists |q: WakeQueue| set == (#[trigger] self.woken(q)).queue.set
  }
}

/// What waking a task needs to know about its executor. Shared by all tasks of
/// one executor. The receiving end of `cross_thread_tx` belongs to the executor, not to
/// this struct: otherwise a queued task would keep its own queue alive.
/// Opaque because Verus rejects the cycle task -> context -> queue -> task.
#[verifier::external_body]
pub struct WakeCtx {
  cross_thread_tx: MpscSender<TaskRef>,
  pub(crate) interrupt: InterruptHandle,
  thread_id: std::thread::ThreadId,
  /// By `WakeQueue`. Queued tasks keep this struct alive and it them, until
  /// `LiveTasks::shut_down` empties the queues.
  queues: [WokenQueue; 2],
}

impl WakeCtx {
  pub uninterp spec fn ids(&self) -> CtxIds;

  /// The executor's thread.
  pub open spec fn thread(&self) -> ThreadId {
    self.ids().thread
  }

  #[verifier::external_body]
  fn from_parts(
    cross_thread_tx: MpscSender<TaskRef>,
    interrupt: InterruptHandle,
    queues: [WokenQueue; 2],
    ids: Ghost<CtxIds>,
    here: Tracked<&IsThread>,
  ) -> (r: Self)
    requires
      queues@.len() == 2,
      queues@[WakeQueue::Local as int].key() == ids@.woken(WakeQueue::Local),
      queues@[WakeQueue::Deferred as int].key() == ids@.woken(WakeQueue::Deferred),
      ids@.thread == here@@,
    ensures
      r.ids() == ids@,
  {
    WakeCtx { cross_thread_tx, interrupt, thread_id: tls::thread_id(), queues }
  }

  /// The context of a new executor on this thread, with what that executor owns.
  pub fn new(cross_thread_tx: MpscSender<TaskRef>, interrupt: InterruptHandle)
    -> (r: (Self, Tracked<ExecutorTokens>))
    ensures
      r.1@.wf(r.0.ids()),
  {
    let (_, Tracked(here)) = thread_id();
    let tracked (turn, _) = TaskSet::new(Set::empty());
    let tracked (live, _) = TaskSet::new(Set::empty());
    let tracked (members, _) = TaskSet::new(Set::empty());
    let ghost k = WokenKey { queue: arbitrary(), live: live.id(), members: members.id(), turn: turn.id(), thread: here@ };
    let (local, Tracked(local_seen), Tracked(sleep)) = WokenQueue::new(Ghost(k));
    let (deferred, Tracked(deferred_seen), _) = WokenQueue::new(Ghost(k));
    let ghost ids = CtxIds {
      thread: here@,
      live: live.id(),
      members: members.id(),
      turn: turn.id(),
      local: local.key().queue,
      deferred: deferred.key().queue,
    };
    let queues = [local, deferred];
    let ctx = Self::from_parts(cross_thread_tx, interrupt, queues, Ghost(ids), Tracked(&here));
    (ctx, Tracked(ExecutorTokens { here, turn, live, members, local: local_seen, sleep, deferred: deferred_seen }))
  }

  #[verifier::external_body]
  #[inline(always)]
  pub fn queue(&self, queue: WakeQueue) -> (r: &WokenQueue)
    ensures r.key() == self.ids().woken(queue),
    opens_invariants none
    no_unwind
  {
    &self.queues[queue as usize]
  }

  /// Whether the caller is on that thread. As `vstd::thread::thread_id`, with the ID cached.
  #[verifier::external_body]
  #[inline(always)]
  pub fn is_here(&self) -> (r: (bool, Tracked<IsThread>))
    ensures
      r.0 <==> r.1@@ == self.thread(),
  {
    (tls::thread_id() == self.thread_id, Tracked::assume_new())
  }

  #[verifier::external_body]
  #[inline(always)]
  pub fn is_same(self: &Arc<Self>, other: &Arc<Self>) -> (r: bool)
    ensures r ==> self == other,
  {
    Arc::ptr_eq(self, other)
  }

  /// Hands a wake over to the executor's thread and interrupts its park.
  #[verifier::external_body]
  pub fn send(&self, task: TaskRef) -> (r: Tracked<WakeNoted>)
    ensures r@.sm_id() == task.sm_id(),
  {
    self.cross_thread_tx.send(task);
    self.interrupt.wake();
    Tracked::assume_new()
  }
}

} // end verus!

/// A waker's data pointer is a `TaskRef`'s; each waker owns one reference.
struct TaskWaker;

impl TaskWaker {
  const VTABLE: &'static RawWakerVTable =
    &RawWakerVTable::new(Self::clone, Self::wake, Self::wake_by_ref, Self::drop);

  unsafe fn clone(data: *const ()) -> RawWaker {
    let task = ManuallyDrop::new(unsafe { TaskRef::from_waker_data(data) });
    std::mem::forget(TaskRef::clone(&task));
    RawWaker::new(data, Self::VTABLE)
  }

  unsafe fn wake(data: *const ()) {
    unsafe { TaskRef::from_waker_data(data) }.wake();
  }

  unsafe fn wake_by_ref(data: *const ()) {
    ManuallyDrop::new(unsafe { TaskRef::from_waker_data(data) }).wake_by_ref();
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
  let raw = RawWaker::new(data, TaskWaker::VTABLE);
  let waker = ManuallyDrop::new(unsafe { Waker::from_raw(raw) });
  f(&mut Context::from_waker(&waker))
}
