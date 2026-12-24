#![cfg_attr(verus_keep_ghost, verus::trusted)]

use std::mem::ManuallyDrop;
use std::sync::atomic::{AtomicBool, Ordering};
use std::task::{Context, RawWaker, RawWakerVTable, Waker};
use lion_reactor::InterruptHandle;
use std::sync::Arc;
use vstd::cell::CellId;
use vstd::prelude::*;
use vstd::resource::Loc;
use vstd::thread::{thread_id, IsThread, ThreadId};
use super::queues::{ExecutorTokens, QueueIds, QueueParts, WokenQueue};
use super::task::TaskRef;
use vstd::tokens::{InstanceId, KeyValueToken, ValueToken};
use super::global_queue::{Arrival, GlobalSm, GlobalView, IdSource};
#[cfg(verus_keep_ghost)]
use super::global_queue::{entry_of, looked};
use super::task_state::TaskSet;
use crate::collections::{mpsc_queue, MpscReceiver, MpscSender};
use crate::tls;

verus! {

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
  /// The `GlobalSm` of the global queue.
  pub global: InstanceId,
  /// The `IdSm` that names the tasks.
  pub tasks: InstanceId,
}

/// What waking a task needs to know about its executor. Shared by all tasks of
/// one executor. The receiving end of `global` belongs to the executor, not to this struct:
/// otherwise a queued task would keep its own queue alive.
/// Opaque because Verus rejects the cycle task -> context -> queue -> task.
#[verifier::external_body]
pub struct WakeCtx {
  global: MpscSender<Arrival>,
  pub(crate) interrupt: InterruptHandle,
  thread_id: std::thread::ThreadId,
  /// The local queue. Queued tasks keep this struct alive and it them, until
  /// `LiveTasks::shut_down` empties the queue.
  local: WokenQueue,
  /// `block_on`'s own future was woken or yielded since its last poll. It is no task, so its
  /// wakes enter no queue; while this is set, the executor must not sleep.
  block_on_woken: AtomicBool,
}

impl WakeCtx {
  pub uninterp spec fn ids(&self) -> CtxIds;

  /// The executor's thread.
  pub open spec fn thread(&self) -> ThreadId {
    self.ids().thread
  }

  /// Makes the global queue too, whose log is that of `ids.global`.
  #[verifier::external_body]
  fn from_parts(
    interrupt: InterruptHandle,
    local: WokenQueue,
    ids: Ghost<CtxIds>,
    here: Tracked<&IsThread>,
  ) -> (r: (Self, GlobalReceiver))
    requires
      local.key() == ids@,
      ids@.thread == here@@,
    ensures
      r.0.ids() == ids@,
      r.1.ids() == ids@,
  {
    let (global, receiver) = mpsc_queue();
    (WakeCtx { global, interrupt, thread_id: tls::thread_id(), local, block_on_woken: AtomicBool::new(false) }, receiver)
  }

  /// The context of a new executor on this thread, with what that executor owns.
  pub fn new(interrupt: InterruptHandle) -> (r: (Self, GlobalReceiver, Tracked<ExecutorTokens>))
    ensures
      r.1.ids() == r.0.ids(),
      r.2@.wf(r.0.ids()),
  {
    let (_, Tracked(here)) = thread_id();
    let tracked (turn, _) = TaskSet::new(Set::empty());
    let tracked (live, _) = TaskSet::new(Set::empty());
    let tracked (members, _) = TaskSet::new(Set::empty());
    let tracked (global, wake_log) = GlobalView::new();
    let tracked (source, ids, live_ids) = IdSource::new();
    let (local, Tracked(local_seen), Tracked(sleep)) = QueueParts::new();
    let ghost ctx_ids = CtxIds {
      thread: here@,
      live: live.id(),
      members: members.id(),
      turn: turn.id(),
      local: local.ids(),
      global: global.id(),
      tasks: ids.id(),
    };
    let local = WokenQueue::new(Ghost(ctx_ids), local, Tracked(source), Tracked(wake_log));
    let (ctx, receiver) = Self::from_parts(interrupt, local, Ghost(ctx_ids), Tracked(&here));
    (ctx, receiver, Tracked(ExecutorTokens {
      here, turn, live, members, local: local_seen, sleep, global, ids, live_ids,
    }))
  }

  #[verifier::external_body]
  #[inline(always)]
  pub fn local(&self) -> (r: &WokenQueue)
    ensures r.key() == self.ids(),
    opens_invariants none
    no_unwind
  {
    &self.local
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

  /// `block_on`'s future wants another poll.
  #[verifier::external_body]
  pub fn wake_block_on(&self) {
    // A swap, not a store: that would hide what an earlier waker wrote.
    self.block_on_woken.swap(true, Ordering::AcqRel);
    if tls::thread_id() != self.thread_id {
      self.interrupt.wake();
    }
  }

  /// Whether `block_on`'s future was woken since the last call. What the waker wrote before is
  /// visible afterwards.
  #[verifier::external_body]
  pub fn take_block_on_woken(&self) -> bool {
    self.block_on_woken.swap(false, Ordering::AcqRel)
  }

  /// Puts a task into the global queue and interrupts the executor's park, unless this is its
  /// thread. The log says so from the instant on in which the task gets its place. That comes
  /// after all that the worker has `seen`, if it is the one that sends. Nobody reads the entry
  /// if the executor is gone.
  #[verifier::external_body]
  pub fn send(&self, arrival: Arrival, seen: Tracked<Option<&GlobalView>>) -> (r: Tracked<GlobalSm::sent>)
    requires
      arrival.ctx_ids() == self.ids(),
      arrival.ok(),
      seen@ matches Some(seen) ==> seen.id() == self.ids().global,
    ensures
      seen@ matches Some(seen) ==> r@.key() >= seen@.len(),
      r@.instance_id() == self.ids().global,
      r@.value() == arrival.entry(),
  {
    self.global.send(arrival);
    if tls::thread_id() != self.thread_id {
      self.interrupt.wake();
    }
    Tracked::assume_new()
  }
}

/// The executor's end of the global queue.
pub type GlobalReceiver = MpscReceiver<Arrival>;

impl MpscReceiver<Arrival> {
  /// Those of the `WakeCtx` with the other end.
  pub uninterp spec fn ids(&self) -> CtxIds;

  /// Takes the oldest entry, or finds that there is none. The log says so, after what joined
  /// since the last look.
  #[verifier::external_body]
  pub fn take(&self, seen: Tracked<&mut GlobalView>) -> (r: Option<Arrival>)
    requires
      old(seen@).id() == self.ids().global,
    ensures
      final(seen@).id() == old(seen@).id(),
      looked(old(seen@)@, final(seen@)@, entry_of(r)),
      r matches Some(arrival) ==> arrival.ctx_ids() == self.ids() && arrival.ok(),
  {
    self.try_recv()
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
