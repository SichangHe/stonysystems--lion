use vstd::prelude::*;
use crate::composed::spec::state::*;
use crate::composed::spec::types::TaskId;
#[cfg(verus_keep_ghost)]
use crate::executor::invariants::fifo_task_selection::drop_n;
use crate::executor::spec::events::*;
use crate::executor::spec::log::{Log as ExecutorLog, *};
use crate::reactor::spec::log::Log as ReactorLog;
use crate::utilities::spec::log::Log as TaskLog;

// A runtime with any number of workers. Each worker has its own queue, reactor, tasks, and logs. There is no log of
// all workers together, so nothing says in what order events of two workers came. Workers number their
// tasks on their own, so a `TaskId` means something only together with its worker.

verus! {

/// Which worker.
pub type Wid = int;

pub ghost struct WorkerLogs {
  /// The log of the worker's queue. Any thread writes there at once: `Waking` in the step that wins a wake,
  /// `Joined` when the task gets its place.
  pub queue: Seq<QueueEvent>,
  /// The worker's own log. It has the worker's steps, and a copy of the queue's log as far as the worker has seen it.
  pub worker: ExecutorLog,
  /// The log of the worker's reactor. As in the code, each worker has its own. OPEN: one reactor for all would need a log
  /// outside of the workers, and an assumption about whoever runs it.
  pub reactor: ReactorLog,
  /// What each task of this worker did in its polls.
  pub tasks: Map<TaskId, TaskLog>,
  /// The same for futures that are no tasks but use the reactor too, such as that of `block_on`. Under numbers that no
  /// task has.
  pub others: Map<TaskId, TaskLog>,
}

/// Numbers that stay the same all along a run. The theorem holds for any of them.
pub ghost struct Limits {
  /// How many turns a tick has.
  pub per_tick: nat,
  /// At most so many tasks wait in the queue.
  pub max_local_q: nat,
  /// The task is finished after so many polls.
  pub max_polls: nat,
  /// So many ticks of its owner until a task that waits for another task or thread is back in the queue. Also
  /// the limit between a `Waking` and its `Joined`.
  pub max_wake_ticks: nat,
  /// So many rounds of the reactor until the clock shows the deadline of a timer of the task.
  pub max_timer_rounds: nat,
  /// So many until its socket is ready.
  pub max_io_rounds: nat,
}

pub ghost struct RuntimeState {
  pub workers: Seq<WorkerLogs>,
  pub limits: Limits,
}

impl RuntimeState {
  pub open spec fn has_worker(self, w: Wid) -> bool {
    0 <= w < self.workers.len()
  }

  /// What worker w sees of itself, its reactor, and its tasks.
  pub open spec fn view(self, w: Wid) -> WorkerView {
    let l = self.workers[w];
    WorkerView { executor_log: l.worker, reactor_log: l.reactor, task_logs: l.tasks, limits: self.limits }
  }

  /// The same with all futures that use w's reactor, also those that are no tasks.
  pub open spec fn view_with_others(self, w: Wid) -> WorkerView {
    WorkerView { task_logs: self.workers[w].tasks.union_prefer_right(self.workers[w].others), ..self.view(w) }
  }
}

// === The owner of a task ===

/// A queue's log says something about tid.
pub open spec fn names(e: QueueEvent, tid: TaskId) -> bool {
  match e {
    QueueEvent::Waking(id) => id == tid,
    QueueEvent::Joined(j) => j.id == tid,
    QueueEvent::FoundEmpty => false,
  }
}

/// Task tid of worker w: it joined w's queue when it was new. So w is its owner.
/// The theorem starts when the task is in some queue, so it holds however that worker was chosen. PLANNED, if a thread
/// outside of the runtime spawns the task: the shorter of two random queues, until there is stealing.
pub open spec fn owns(s: RuntimeState, w: Wid, tid: TaskId) -> bool {
  0 <= w < s.workers.len()
    && s.workers[w].queue.contains(QueueEvent::Joined(Joined { id: tid, how: How::Spawned }))
}

/// Every wake sends the task to its owner, whoever wakes it. So w's queue and its log have only tasks of w, and only
/// w polls them. The code does this today: a task keeps the queue that it was spawned into.
/// OPEN: the human has not decided whether it stays so. If the waking worker may keep the task, `TaskId`s must be
/// unique in the runtime, and the owner changes.
pub open spec fn wakes_go_to_owner(s: RuntimeState, w: Wid) -> bool {
  forall |i: int, tid: TaskId|
    0 <= i < s.workers[w].queue.len() && #[trigger] names(s.workers[w].queue[i], tid) ==> owns(s, w, tid)
}

// === The queue and its two logs ===

/// The tasks that ever joined, in order.
pub open spec fn joined_ids(q: Seq<QueueEvent>) -> Seq<TaskId>
  decreases q.len(),
{
  if q.len() == 0 {
    Seq::empty()
  } else {
    let before = joined_ids(q.drop_last());
    if let QueueEvent::Joined(j) = q.last() { before.push(j.id) } else { before }
  }
}

/// How many entries the worker's polls used up.
pub open spec fn n_taken(l: ExecutorLog) -> nat
  decreases l.len(),
{
  if l.len() == 0 {
    0
  } else {
    n_taken(l.drop_last()) + if is_poll_task(l.last()) { get_poll_consumed(l.last()) } else { 0 }
  }
}

/// The queue as it is now, front first: all that joined but what the worker took out.
pub open spec fn waiting(l: WorkerLogs) -> Seq<TaskId> {
  drop_n(joined_ids(l.queue), n_taken(l.worker))
}

/// The worker's copy of the queue's log. Same as `queue_log` in lion-executor.
pub open spec fn copied(l: ExecutorLog) -> Seq<QueueEvent>
  decreases l.len(),
{
  if l.len() == 0 {
    Seq::empty()
  } else {
    let before = copied(l.drop_last());
    if is_news(l.last()) { before.push(l.last()->Queue_0) } else { before }
  }
}

/// PROVEN in lion-executor (`Executor::inv`): the worker's copy is the start of the queue's log.
pub open spec fn copy_is_right(l: WorkerLogs) -> bool {
  copied(l.worker).is_prefix_of(l.queue)
}

pub open spec fn joins_woken_at(q: Seq<QueueEvent>, j: int, tid: TaskId) -> bool {
  0 <= j < q.len() && q[j] == QueueEvent::Joined(Joined { id: tid, how: How::Woken })
}

/// A thread won the wake of tid at i, and has not put it into the queue yet.
pub open spec fn on_its_way_since(q: Seq<QueueEvent>, i: int, tid: TaskId) -> bool {
  &&& 0 <= i < q.len() && q[i] == QueueEvent::Waking(tid)
  &&& forall |j: int| j > i ==> !#[trigger] joins_woken_at(q, j, tid)
}

/// tid was woken and not polled since: it waits in w's queue, or is on its way there.
pub open spec fn is_woken(s: RuntimeState, w: Wid, tid: TaskId) -> bool {
  let q = s.workers[w].queue;
  waiting(s.workers[w]).contains(tid) || exists |i: int| #[trigger] on_its_way_since(q, i, tid)
}

}
