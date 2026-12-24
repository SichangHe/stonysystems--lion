use vstd::prelude::*;
use crate::composed::spec::state::*;
use crate::composed::spec::types::TaskId;
pub use crate::executor::spec::types::WorkerId;
#[cfg(verus_keep_ghost)]
use crate::executor::invariants::fifo_task_selection::{fifo_queue_at, stolen_were_first};
use crate::executor::spec::events::*;
use crate::executor::spec::log::{Log as ExecutorLog, *};
use crate::reactor::spec::log::Log as ReactorLog;
use crate::utilities::spec::log::Log as TaskLog;

// A runtime with any number of workers. Each worker has its own queue, reactor, tasks, and logs. There is no log of
// all workers together, so nothing says in what order events of two workers came. Each worker has its own map of tasks here, so
// a `TaskId` is looked up together with its worker. In the code, all workers take their IDs from one source, which gives none
// twice. This theorem does not need that, but the one with stealing (`crate::stealing`) does.
//
// The thread that calls `block_on` is no worker, and is not in here. Its future is no task.

verus! {

pub ghost struct WorkerLogs {
  /// The log of the worker's queue. Any thread writes `Joined` there, under the lock of the queue, when it puts a task into it. A
  /// wake and the joining of the queue are one step, as a task's flags lie under the same lock.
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
  pub open spec fn has_worker(self, w: WorkerId) -> bool {
    0 <= w < self.workers.len()
  }

  /// What worker w sees of itself, its reactor, and its tasks.
  pub open spec fn view(self, w: WorkerId) -> WorkerView {
    let l = self.workers[w];
    WorkerView {
      executor_log: l.worker, reactor_log: l.reactor, task_logs: l.tasks, events: l.events, limits: self.limits,
    }
  }
}

// === The owner of a task ===

/// Task tid of worker w: it joined w's queue when it was new. So w is its owner.
/// It stays the owner for the whole life of the task, as this theorem assumes that nobody steals it.
/// PROVEN in lion-executor (`WokenQueue::wake`): a woken task joins only the queue of its owner. The theorem does
/// not need it, since `called_wakers_wake` and `somebody_wakes_in_time` already say that the task is in w's queue.
/// The theorem starts when the task is in some queue, so it holds however that worker was chosen. If a thread that is no worker
/// spawns the task, the workers take turns.
pub open spec fn owns(s: RuntimeState, w: WorkerId, tid: TaskId) -> bool {
  0 <= w < s.workers.len()
    && s.workers[w].queue.contains(QueueEvent::Joined(Joined { id: tid, how: How::Spawned }))
}

// === The queue and its two logs ===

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

/// The worker's own log, if it looked at its queue now and copied all that is new there.
pub open spec fn looked(l: WorkerLogs) -> ExecutorLog {
  l.worker + l.queue.skip(copied(l.worker).len() as int).map_values(|e: QueueEvent| ExecutorEvent::Queue(e))
}

/// The queue as it is now, front first.
pub open spec fn waiting(l: WorkerLogs) -> Seq<TaskId> {
  fifo_queue_at(looked(l), looked(l).len() as int)
}

/// Only the worker logs that it found nothing, in its own log.
pub open spec fn no_look_in(q: Seq<QueueEvent>) -> bool {
  forall |i: int| 0 <= i < q.len() ==> !(#[trigger] q[i] is FoundEmpty)
}

/// No event of this queue says that another worker stole tid.
pub open spec fn nobody_steals(q: Seq<QueueEvent>, tid: TaskId) -> bool {
  forall |i: int| 0 <= i < q.len() ==> !loses(ExecutorEvent::Queue(#[trigger] q[i]), tid)
}

/// What the worker has not seen yet keeps to the rules, too: a thief takes the first tasks. A steal by this worker is never new to
/// it. PROVEN in lion-executor (`Executor::inv`).
pub open spec fn news_ok(l: WorkerLogs) -> bool {
  &&& forall |i: int| l.worker.len() <= i && #[trigger] is_stolen_at(looked(l), i) ==> stolen_were_first(looked(l), i)
  &&& forall |i: int| l.worker.len() <= i ==> !#[trigger] is_theft_at(looked(l), i)
}

}
