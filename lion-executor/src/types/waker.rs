#![cfg_attr(verus_keep_ghost, verus::trusted)]

use std::marker::PhantomData;
use std::mem::ManuallyDrop;
use std::task::{Context, RawWaker, RawWakerVTable, Waker};
use lion_reactor::InterruptHandle;
use std::sync::Arc;
use vstd::cell::CellId;
use vstd::prelude::*;
use vstd::resource::Loc;
use vstd::thread::{thread_id, IsThread, ThreadId};
use super::queues::{SharedQueue, WokenKey, WokenQueue};
use super::task::TaskRef;
use super::task_state::{TaskKey, TaskSet};
use crate::{coop, tls};

verus! {

/// Where a woken task waits until its executor looks for wakes.
#[derive(Clone, Copy)]
pub enum WakeQueue {
  Task,
  Reactor,
  /// Tasks that yielded, to run after the others.
  Deferred,
  /// Wakes from other threads: the two sides of the only `SharedQueue`.
  RemoteA,
  RemoteB,
}

impl WakeQueue {
  #[inline(always)]
  #[verifier::when_used_as_spec(spec_is_remote)]
  pub fn is_remote(self) -> (r: bool)
    ensures r == self.is_remote(),
    opens_invariants none
    no_unwind
  {
    matches!(self, WakeQueue::RemoteA | WakeQueue::RemoteB)
  }

  pub open spec fn spec_is_remote(self) -> bool {
    self is RemoteA || self is RemoteB
  }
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
  pub remote_a: (Loc, CellId),
  pub remote_b: (Loc, CellId),
}

impl CtxIds {
  pub open spec fn woken(self, queue: WakeQueue) -> WokenKey {
    let (set, cell) = match queue {
      WakeQueue::Task => self.task,
      WakeQueue::Reactor => self.reactor,
      WakeQueue::Deferred => self.deferred,
      WakeQueue::RemoteA => self.remote_a,
      WakeQueue::RemoteB => self.remote_b,
    };
    WokenKey { cell, set, live: self.live, local: self.local, thread: self.thread }
  }

  pub open spec fn has_queue(self, set: Loc) -> bool {
    set == self.local || exists |q: WakeQueue| set == (#[trigger] self.woken(q)).set
  }
}

/// What waking a task needs to know about its executor. Shared by all tasks of
/// one executor.
/// Opaque because Verus rejects the cycle task -> context -> queue -> task.
#[verifier::external_body]
pub struct WakeCtx {
  pub(crate) interrupt: InterruptHandle,
  thread_id: std::thread::ThreadId,
  /// By `WakeQueue`. Queued tasks keep this struct alive and it them, until
  /// `LiveTasks::shut_down` empties the queues.
  queues: [WokenQueue; 3],
  remote: SharedQueue,
}

impl WakeCtx {
  pub uninterp spec fn ids(&self) -> CtxIds;

  /// The executor's thread.
  pub open spec fn thread(&self) -> ThreadId {
    self.ids().thread
  }

  #[verifier::external_body]
  fn from_parts(
    interrupt: InterruptHandle,
    queues: [WokenQueue; 3],
    remote: SharedQueue,
    ids: Ghost<CtxIds>,
    here: Tracked<&IsThread>,
  ) -> (r: Self)
    requires
      queues@.len() == 3,
      queues@[WakeQueue::Task as int].key() == ids@.woken(WakeQueue::Task),
      queues@[WakeQueue::Reactor as int].key() == ids@.woken(WakeQueue::Reactor),
      queues@[WakeQueue::Deferred as int].key() == ids@.woken(WakeQueue::Deferred),
      remote.key().a == ids@.woken(WakeQueue::RemoteA),
      remote.key().b == ids@.woken(WakeQueue::RemoteB),
      ids@.thread == here@@,
    ensures
      r.ids() == ids@,
  {
    WakeCtx { interrupt, thread_id: tls::thread_id(), queues, remote }
  }

  /// The context of a new executor on this thread, and the empty sets for its local queue
  /// and its live tasks.
  pub fn new(interrupt: InterruptHandle)
    -> (r: (Self, Tracked<IsThread>, Tracked<TaskSet>, Tracked<TaskSet>))
    ensures
      r.1@@ == r.0.thread(),
      r.2@.id() == r.0.ids().local && r.2@@ == Set::<TaskKey>::empty(),
      r.3@.id() == r.0.ids().live && r.3@@ == Set::<TaskKey>::empty(),
  {
    let (_, Tracked(here)) = thread_id();
    let tracked (local, _) = TaskSet::new(Set::empty());
    let tracked (live, _) = TaskSet::new(Set::empty());
    let task = WokenQueue::new(Ghost(here@), Ghost(live.id()), Ghost(local.id()));
    let reactor = WokenQueue::new(Ghost(here@), Ghost(live.id()), Ghost(local.id()));
    let deferred = WokenQueue::new(Ghost(here@), Ghost(live.id()), Ghost(local.id()));
    let remote = SharedQueue::new(Ghost(here@), Ghost(live.id()), Ghost(local.id()));
    let ghost ids = CtxIds {
      thread: here@,
      live: live.id(),
      local: local.id(),
      task: (task.key().set, task.key().cell),
      reactor: (reactor.key().set, reactor.key().cell),
      deferred: (deferred.key().set, deferred.key().cell),
      remote_a: (remote.key().a.set, remote.key().a.cell),
      remote_b: (remote.key().b.set, remote.key().b.cell),
    };
    let queues = [task, reactor, deferred];
    let ctx = Self::from_parts(interrupt, queues, remote, Ghost(ids), Tracked(&here));
    (ctx, Tracked(here), Tracked(local), Tracked(live))
  }

  #[verifier::external_body]
  #[inline(always)]
  pub fn queue(&self, queue: WakeQueue) -> (r: &WokenQueue)
    requires !queue.is_remote(),
    ensures r.key() == self.ids().woken(queue),
    opens_invariants none
    no_unwind
  {
    &self.queues[queue as usize]
  }

  #[verifier::external_body]
  #[inline(always)]
  pub fn remote(&self) -> (r: &SharedQueue)
    ensures
      r.key().a == self.ids().woken(WakeQueue::RemoteA),
      r.key().b == self.ids().woken(WakeQueue::RemoteB),
    opens_invariants none
    no_unwind
  {
    &self.remote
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

  /// Ends the executor's park, or keeps the next one from sleeping. On the executor's own
  /// thread that takes no system call.
  ///
  /// It is needed there too. What `block_on`'s future spawns, the next tick always finds before
  /// its park. But a task may spawn in the last poll that the tick had left before the park, and
  /// the destructor of a timer's waker inside the park.
  #[verifier::external_body]
  pub fn interrupt(&self) {
    if tls::thread_id() == self.thread_id {
      self.interrupt.wake_here();
    } else {
      self.interrupt.wake();
    }
  }
}

} // end verus!

/// A waker's data pointer is a `TaskRef`'s; each waker owns one reference.
/// Trusted: that each function here takes, keeps or adds as many references as its waker owns
/// before and after. Why Verus cannot check it: see `TaskRef::from_waker_data`.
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

verus! {

/// Makes `task` the current task until this is dropped, also by a panic. This and the waker
/// borrow `task`'s reference, so that polling a task that stores no waker leaves the count alone.
#[verifier::external_body]
pub(crate) struct TaskContext<'a> {
  waker: ManuallyDrop<Waker>,
  outer: *const (),
  task: PhantomData<&'a TaskRef>,
  /// Gives back what was left of the outer budget.
  _budget: coop::Restore,
}

impl<'a> TaskContext<'a> {
  #[verifier::external_body]
  #[inline(always)]
  pub(crate) fn enter(task: &'a TaskRef) -> Self {
    let data = task.raw() as *const ();
    let raw = RawWaker::new(data, TaskWaker::<false>::VTABLE);
    TaskContext {
      waker: ManuallyDrop::new(unsafe { Waker::from_raw(raw) }),
      outer: tls::CURRENT_TASK.replace(data),
      task: PhantomData,
      _budget: coop::start_turn(),
    }
  }

  #[verifier::external_body]
  #[inline(always)]
  pub(crate) fn context(&self) -> Context<'_> {
    Context::from_waker(&self.waker)
  }
}

}

impl Drop for TaskContext<'_> {
  fn drop(&mut self) {
    tls::CURRENT_TASK.set(self.outer);
  }
}

/// Wakes `task`, and keeps its memory, but not its future.
pub(crate) fn waker_of(task: &TaskRef) -> Waker {
  unsafe { Waker::from_raw(TaskWaker::<false>::clone(task.raw() as *const ())) }
}

/// What a socket gives to the reactor: wakes the current task as the reactor's wakes do. If
/// `cx` is not the task's own, as in `FuturesUnordered`, only its waker tells whom to poll.
pub fn reactor_waker(cx: &Context<'_>) -> Waker {
  tls::with_current_task(|data| {
    // SAFETY: the current task's data.
    (cx.waker().data() == data).then(|| unsafe { Waker::from_raw(TaskWaker::<true>::clone(data)) })
  })
  .flatten()
  .unwrap_or_else(|| cx.waker().clone())
}
