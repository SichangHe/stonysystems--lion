#![cfg_attr(verus_keep_ghost, verus::trusted)]

use std::mem::ManuallyDrop;
use std::task::{Context, RawWaker, RawWakerVTable, Waker};
use lion_reactor::InterruptHandle;
use std::sync::Arc;
use vstd::cell::CellId;
use vstd::prelude::*;
use vstd::resource::Loc;
use vstd::thread::{thread_id, IsThread, ThreadId};
use super::queues::{WokenKey, WokenQueue};
use super::task::TaskRef;
use super::task_state::{TaskSet, WakeNoted};
use crate::collections::MpscSender;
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

/// What the proofs know about a `WakeCtx`: the executor's thread and its `TaskSet`s.
pub ghost struct CtxIds {
  pub thread: ThreadId,
  /// The set of its `LiveTasks`.
  pub live: Loc,
  /// The sets and cells of its queues.
  pub local: Loc,
  pub task: (Loc, CellId),
  pub reactor: (Loc, CellId),
  pub deferred: (Loc, CellId),
}

impl CtxIds {
  pub open spec fn woken(self, queue: WakeQueue) -> WokenKey {
    let (set, cell) = match queue {
      WakeQueue::Task => self.task,
      WakeQueue::Reactor => self.reactor,
      WakeQueue::Deferred => self.deferred,
    };
    WokenKey { cell, set, live: self.live, local: self.local, thread: self.thread }
  }

  pub open spec fn has_queue(self, set: Loc) -> bool {
    set == self.local || exists |q: WakeQueue| set == (#[trigger] self.woken(q)).set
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
  queues: [WokenQueue; 3],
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
    queues: [WokenQueue; 3],
    ids: Ghost<CtxIds>,
    here: Tracked<&IsThread>,
  ) -> (r: Self)
    requires
      queues@.len() == 3,
      queues@[WakeQueue::Task as int].key() == ids@.woken(WakeQueue::Task),
      queues@[WakeQueue::Reactor as int].key() == ids@.woken(WakeQueue::Reactor),
      queues@[WakeQueue::Deferred as int].key() == ids@.woken(WakeQueue::Deferred),
      ids@.thread == here@@,
    ensures
      r.ids() == ids@,
  {
    WakeCtx { cross_thread_tx, interrupt, thread_id: tls::thread_id(), queues }
  }

  /// The context of a new executor on this thread, and the empty sets for its local queue
  /// and its live tasks.
  pub fn new(cross_thread_tx: MpscSender<TaskRef>, interrupt: InterruptHandle)
    -> (r: (Self, Tracked<IsThread>, Tracked<TaskSet>, Tracked<TaskSet>))
    ensures
      r.1@@ == r.0.thread(),
      r.2@.id() == r.0.ids().local && r.2@@ == Set::<nat>::empty(),
      r.3@.id() == r.0.ids().live && r.3@@ == Set::<nat>::empty(),
  {
    let (_, Tracked(here)) = thread_id();
    let tracked (local, _) = TaskSet::new(Set::empty());
    let tracked (live, _) = TaskSet::new(Set::empty());
    let task = WokenQueue::new(Ghost(here@), Ghost(live.id()), Ghost(local.id()));
    let reactor = WokenQueue::new(Ghost(here@), Ghost(live.id()), Ghost(local.id()));
    let deferred = WokenQueue::new(Ghost(here@), Ghost(live.id()), Ghost(local.id()));
    let ghost ids = CtxIds {
      thread: here@,
      live: live.id(),
      local: local.id(),
      task: (task.key().set, task.key().cell),
      reactor: (reactor.key().set, reactor.key().cell),
      deferred: (deferred.key().set, deferred.key().cell),
    };
    let queues = [task, reactor, deferred];
    let ctx = Self::from_parts(cross_thread_tx, interrupt, queues, Ghost(ids), Tracked(&here));
    (ctx, Tracked(here), Tracked(local), Tracked(live))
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

/// Wakes `task`, and keeps its memory, but not its future. Must not be woken before the task's first poll: see `abort`
/// in `join_handle.rs`.
pub(crate) fn waker_of(task: &TaskRef) -> Waker {
  // SAFETY: `clone` takes the data of a task that lives, and gives a new reference.
  unsafe { Waker::from_raw(TaskWaker::<false>::clone(task.raw() as *const ())) }
}

pub fn create_reactor_waker_for_current() -> Waker {
  let raw = tls::with_current_task(|data| unsafe { TaskWaker::<true>::clone(data) })
    .expect("create_reactor_waker_for_current called outside task context");
  unsafe { Waker::from_raw(raw) }
}
