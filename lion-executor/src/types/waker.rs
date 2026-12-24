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
use super::ids::IdSource;
use super::queue_state::{QueueSm, Sleep, SleepStage, SleepToken};
use super::task_state::TaskSet;
use lion_executor_spec::events::Joined;
use crate::{coop, tls};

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
  pub queue: QueueIds,
  /// The `IdSm` that names the tasks.
  pub tasks: InstanceId,
}

/// What waking a task needs to know about its executor. Shared by all tasks of
/// one executor.
/// Opaque because Verus rejects the cycle task -> context -> queue -> task.
#[verifier::external_body]
pub struct WakeCtx {
  pub(crate) interrupt: InterruptHandle,
  thread_id: std::thread::ThreadId,
  /// Queued tasks keep this struct alive and it them, until `LiveTasks::shut_down` empties the
  /// queue.
  queue: WokenQueue,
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

  #[verifier::external_body]
  fn from_parts(
    interrupt: InterruptHandle,
    queue: WokenQueue,
    ids: Ghost<CtxIds>,
    here: Tracked<&IsThread>,
  ) -> (r: Self)
    requires
      queue.key() == ids@,
      ids@.thread == here@@,
    ensures
      r.ids() == ids@,
  {
    WakeCtx { interrupt, thread_id: tls::thread_id(), queue, block_on_woken: AtomicBool::new(false) }
  }

  /// The context of a new executor on this thread, with what that executor owns.
  pub fn new(interrupt: InterruptHandle) -> (r: (Self, Tracked<ExecutorTokens>))
    ensures
      r.1@.wf(r.0.ids()),
  {
    let (_, Tracked(here)) = thread_id();
    let tracked (turn, _) = TaskSet::new(Set::empty());
    let tracked (live, _) = TaskSet::new(Set::empty());
    let tracked (members, _) = TaskSet::new(Set::empty());
    let tracked (source, ids, live_ids) = IdSource::new();
    let (queue, Tracked(seen), Tracked(sleep)) = QueueParts::new();
    let ghost ctx_ids = CtxIds {
      thread: here@,
      live: live.id(),
      members: members.id(),
      turn: turn.id(),
      queue: queue.ids(),
      tasks: ids.id(),
    };
    let queue = WokenQueue::new(Ghost(ctx_ids), queue, Tracked(source));
    let ctx = Self::from_parts(interrupt, queue, Ghost(ctx_ids), Tracked(&here));
    (ctx, Tracked(ExecutorTokens { here, turn, live, members, seen, sleep, ids, live_ids }))
  }

  #[verifier::external_body]
  #[inline(always)]
  pub fn queue(&self) -> (r: &WokenQueue)
    ensures r.key() == self.ids(),
    opens_invariants none
    no_unwind
  {
    &self.queue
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

  /// The worker says that it will sleep. From now on `tell` and `wake_block_on` end the sleep. It must look for
  /// work after this: nothing ends the sleep for what came before.
  #[verifier::external_body]
  #[inline(always)]
  pub fn will_sleep(&self, Tracked(sleep): Tracked<&mut SleepToken>)
    requires
      old(sleep).id() == self.ids().queue.sm,
      old(sleep)@.stage is Awake,
    ensures
      final(sleep).id() == old(sleep).id(),
      final(sleep)@ == (Sleep {
        stage: SleepStage::AboutToSleep { queue_empty: false, block_on_quiet: false }, ..old(sleep)@
      }),
  {
    self.interrupt.will_sleep();
  }

  /// `take_block_on_woken` for the look before a sleep.
  #[verifier::external_body]
  #[inline(always)]
  pub fn block_on_woken_before_sleep(&self, Tracked(sleep): Tracked<&mut SleepToken>) -> (r: bool)
    requires
      old(sleep).id() == self.ids().queue.sm,
      old(sleep)@.stage is AboutToSleep,
    ensures
      final(sleep).id() == old(sleep).id(),
      final(sleep)@ == (Sleep {
        stage: SleepStage::AboutToSleep { queue_empty: old(sleep)@.stage->queue_empty, block_on_quiet: !r },
        ..old(sleep)@
      }),
  {
    self.take_block_on_woken()
  }

  /// Nobody needs to end a sleep now. Only saves system calls.
  #[verifier::external_body]
  #[inline(always)]
  pub fn awake(&self, sleep: Tracked<&SleepToken>)
    requires
      sleep@.id() == self.ids().queue.sm,
      // Otherwise a wake would be lost.
      sleep@@.stage == (SleepStage::Asleep { may_wait: false }),
  {
    self.interrupt.awake();
  }

  /// Tells the worker that a task joined: ends its sleep, unless this is its thread.
  #[verifier::external_body]
  pub fn tell(&self, joined: Tracked<QueueSm::joined>) -> (r: Tracked<Told>)
    requires
      joined@.instance_id() == self.ids().queue.sm,
    ensures
      r@.queue() == joined@.instance_id(),
      r@.joined() == joined@.value(),
  {
    if tls::thread_id() != self.thread_id {
      self.interrupt.wake();
    }
    Tracked::assume_new()
  }
}

/// Shows that the worker was told of a task that joined. Only `WakeCtx::tell` makes one.
pub tracked struct Told {
  ghost queue: InstanceId,
  ghost joined: Joined,
}

impl Told {
  pub closed spec fn queue(self) -> InstanceId {
    self.queue
  }

  pub closed spec fn joined(self) -> Joined {
    self.joined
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
    unsafe { TaskRef::from_waker_data(data) }.wake(Tracked::assume_new());
  }

  unsafe fn wake_by_ref(data: *const ()) {
    ManuallyDrop::new(unsafe { TaskRef::from_waker_data(data) }).wake_by_ref(Tracked::assume_new());
  }

  unsafe fn drop(data: *const ()) {
    drop(unsafe { TaskRef::from_waker_data(data) });
  }
}

/// Wakes `task`, and keeps its memory, but not its future. Must not be woken before the task's first poll:
/// see `TaskRef::accepted`.
pub(crate) fn waker_of(task: &TaskRef) -> Waker {
  // SAFETY: `clone` takes the data of a task that lives, and gives a new reference.
  unsafe { Waker::from_raw(TaskWaker::clone(task.raw() as *const ())) }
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
  let _outer_budget = coop::start_turn();
  let raw = RawWaker::new(data, TaskWaker::VTABLE);
  let waker = ManuallyDrop::new(unsafe { Waker::from_raw(raw) });
  f(&mut Context::from_waker(&waker))
}
