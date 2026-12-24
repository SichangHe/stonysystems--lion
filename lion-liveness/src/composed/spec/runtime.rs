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
//
// The thread that calls `block_on` is no worker, and is not in here. Its future is no task.

verus! {

/// Which worker.
pub type Wid = int;

pub ghost struct WorkerLogs {
  /// The log of the worker's queue. Any thread writes `Joined` there, under the lock of the queue, when it puts a task into it. The
  /// theorem does not look at `Waking`: a wake and the joining of the queue are one step, as a task's flags lie under the same lock.
  /// PLANNED: the code still has atomic flags and writes `Waking` before.
  pub queue: Seq<QueueEvent>,
  /// The worker's own log. It has the worker's steps, and a copy of the queue's log as far as the worker has seen it.
  pub worker: ExecutorLog,
  /// The log of the worker's reactor. Each worker has its own.
  pub reactor: ReactorLog,
  /// What each task of this worker did in its polls.
  pub tasks: Map<TaskId, TaskLog>,
  /// Which event in this reactor's log came from operation i of a task: `events[(tid, i)]`. Only operations on timers and
  /// sockets have one, and only if they went to this reactor.
  pub events: Map<(TaskId, int), int>,
}

/// Numbers that stay the same all along a run. The theorem holds for any of them.
pub ghost struct Limits {
  /// How many turns a tick has.
  pub per_tick: nat,
  /// At most so many tasks wait in the queue.
  pub max_local_q: nat,
  /// The task is finished after so many polls.
  pub max_polls: nat,
  /// So many ticks of its owner until a task that waits for another task or thread is back in the queue.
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
    WorkerView {
      executor_log: l.worker, reactor_log: l.reactor, task_logs: l.tasks, events: l.events, limits: self.limits,
    }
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
/// It stays the owner for the whole life of the task.
/// The theorem starts when the task is in some queue, so it holds however that worker was chosen. If a thread that is no worker
/// spawns the task, the workers take turns.
pub open spec fn owns(s: RuntimeState, w: Wid, tid: TaskId) -> bool {
  0 <= w < s.workers.len()
    && s.workers[w].queue.contains(QueueEvent::Joined(Joined { id: tid, how: How::Spawned }))
}

/// Every wake sends the task to its owner, whoever wakes it. So w's queue and its log have only tasks of w, and only
/// w polls them. The code does this today: a task keeps the queue that it was spawned into.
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

}
