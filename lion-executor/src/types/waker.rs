#![cfg_attr(verus_keep_ghost, verus::trusted)]

use std::mem::ManuallyDrop;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::OnceLock;
use std::task::{Context, RawWaker, RawWakerVTable, Waker};
use lion_reactor::InterruptHandle;
use vstd::cell::CellId;
use vstd::prelude::*;
use super::queues::{ExecutorTokens, QueueIds, QueueParts, WokenQueue};
use super::task::TaskRef;
use vstd::tokens::{InstanceId, KeyValueToken, ValueToken};
use super::ids::IdSource;
use super::queue_state::{QueueSm, Sleep, SleepStage, SleepToken};
use lion_executor_spec::events::Joined;
use crate::crew::Member;
use crate::tls;
use super::WorkerId;

verus! {

/// What the proofs know about a `WakeCtx`: its worker, and that one's queue and tasks.
pub ghost struct CtxIds {
  /// The number of its worker.
  pub worker: WorkerId,
  pub queue: QueueIds,
  /// The `IdSm` that names the tasks.
  pub tasks: InstanceId,
}

/// What waking a task needs to know about the worker that owns it. All tasks of a runtime share the `Table` of these.
/// Opaque because Verus rejects the cycle task -> table -> context -> queue -> task.
#[verifier::external_body]
pub struct WakeCtx {
  pub(crate) interrupt: InterruptHandle,
  /// The worker's thread. Set before its first sleep: until then there is no sleep to end.
  thread_id: OnceLock<std::thread::ThreadId>,
  /// Live tasks keep this struct alive and it them, until `WokenQueue::shut_down` empties the
  /// queue.
  queue: WokenQueue,
  /// `block_on`'s own future was woken or yielded since its last poll. It is no task, so its
  /// wakes enter no queue; while this is set, the executor must not sleep.
  block_on_woken: AtomicBool,
  /// Of a worker whose tasks others may steal. Set before it runs.
  crew: OnceLock<Member>,
}

impl WakeCtx {
  pub uninterp spec fn ids(&self) -> CtxIds;

  #[verifier::external_body]
  fn from_parts(
    interrupt: InterruptHandle,
    queue: WokenQueue,
    ids: Ghost<CtxIds>,
  ) -> (r: Self)
    requires
      queue.key() == ids@,
    ensures
      r.ids() == ids@,
  {
    WakeCtx { interrupt, thread_id: OnceLock::new(), queue, block_on_woken: AtomicBool::new(false), crew: OnceLock::new() }
  }

  /// The context of a new worker, with what its executor owns. `source` names the tasks of the whole runtime. Its queue gets
  /// space for `room` tasks.
  pub fn new(interrupt: InterruptHandle, worker: u16, room: usize, Tracked(source): Tracked<&IdSource>) -> (r: (Self, Tracked<ExecutorTokens>))
    ensures
      r.1@.wf(r.0.ids()),
      r.0.ids().worker == worker && r.0.ids().tasks == source.id(),
  {
    let tracked ids = source.new_log();
    let (queue, Tracked(seen), Tracked(sleep)) = QueueParts::new(Ghost(ids.id()), Ghost(worker as WorkerId), room);
    let ghost ctx_ids = CtxIds {
      worker: worker as WorkerId,
      queue: queue.ids(),
      tasks: ids.id(),
    };
    let queue = WokenQueue::new(Ghost(ctx_ids), worker, queue, Tracked(source.dup()));
    let ctx = Self::from_parts(interrupt, queue, Ghost(ctx_ids));
    (ctx, Tracked(ExecutorTokens { seen, sleep, ids }))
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

  /// `block_on`'s future wants another poll.
  #[verifier::external_body]
  pub fn wake_block_on(&self) {
    // A swap, not a store: that would hide what an earlier waker wrote.
    self.block_on_woken.swap(true, Ordering::AcqRel);
    if self.thread_id.get() != Some(&tls::thread_id()) {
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
    self.thread_id.get_or_init(tls::thread_id);
    self.interrupt.will_sleep();
  }

  /// `take_block_on_woken` for the look before a sleep. If the worker has nothing to do, other workers' tasks may wake it from now on, so it must look
  /// for them after this. `has_task`: whether it has one of its own.
  #[verifier::external_body]
  #[inline(always)]
  pub fn block_on_woken_before_sleep(&self, has_task: bool, Tracked(sleep): Tracked<&mut SleepToken>) -> (r: bool)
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
    let woken = self.take_block_on_woken();
    if !has_task && !woken {
      if let Some(me) = self.crew.get() { me.enter_list(); }
    }
    woken
  }

  /// Nobody needs to end a sleep now. Only saves system calls. `waited`: whether this was a sleep. If not, the worker saw a task.
  #[verifier::external_body]
  #[inline(always)]
  pub fn awake(&self, waited: bool, sleep: Tracked<&SleepToken>)
    requires
      sleep@.id() == self.ids().queue.sm,
      // Otherwise a wake would be lost.
      sleep@@.stage == (SleepStage::Asleep { may_wait: false }),
  {
    self.interrupt.awake();
    if let Some(me) = self.crew.get() { me.leave_list(!waited); }
  }

  /// Tells the worker that a task joined: ends its sleep, unless this is its thread. If the worker is busy, then wakes another one, which steals,
  /// if enough tasks wait: `n_waiting` says how many.
  #[verifier::external_body]
  pub fn tell(&self, joined: Tracked<QueueSm::joined>, n_waiting: usize) -> (r: Tracked<Told>)
    requires
      joined@.instance_id() == self.ids().queue.sm,
    ensures
      r@.queue() == joined@.instance_id(),
      r@.joined() == joined@.value(),
  {
    let on_own_thread = self.thread_id.get() == Some(&tls::thread_id());
    if !on_own_thread {
      self.interrupt.wake();
    }
    if let Some(worker) = self.crew.get() { worker.has_task(on_own_thread, n_waiting); }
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

impl WakeCtx {
  /// Before its worker runs.
  pub(crate) fn join_crew(&self, worker: Member) {
    let _ = self.crew.set(worker);
  }
}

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
pub(crate) fn waker_of(task: TaskRef) -> Waker {
  // SAFETY: the waker takes over `task`'s reference.
  unsafe { Waker::from_raw(RawWaker::new(ManuallyDrop::new(task).raw() as *const (), TaskWaker::VTABLE)) }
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
