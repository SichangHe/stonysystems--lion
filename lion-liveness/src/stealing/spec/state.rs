use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use crate::composed::spec::runtime::copied;
use crate::composed::spec::types::TaskId;
pub use crate::executor::spec::types::WorkerId;
#[cfg(verus_keep_ghost)]
use crate::executor::invariants::fifo_task_selection::{drop_n, fifo_queue_at};
use crate::executor::spec::events::*;
use crate::executor::spec::log::{Log as ExecutorLog, *};
use crate::reactor::spec::log::Log as ReactorLog;
use crate::utilities::spec::log::Log as TaskLog;
#[cfg(verus_keep_ghost)]
use lion_executor_spec::fifo_queue::queue_after;

// A runtime whose workers steal from each other, at one moment, and where our task is then.

verus! {

pub ghost struct Worker {
  /// The log of its queue. Any thread writes there, under the lock of the queue.
  pub queue: Seq<QueueEvent>,
  /// Its own log: its steps, and a copy of the queue's log as far as it has seen it.
  pub log: ExecutorLog,
  /// The log of its reactor.
  pub reactor: ReactorLog,
  /// How many entries it has taken out of its queue for the poll that runs now. Its log names a poll only when it ends.
  pub taken: nat,
  /// What it has stolen and not put down yet, front first.
  pub carries: Seq<TaskId>,
}

/// Numbers that stay the same all along a run. The theorem holds for any of them.
pub ghost struct Limits {
  /// How many turns a tick has.
  pub per_tick: nat,
  /// At most so many tasks wait in a queue while ours is in it.
  pub max_local_q: nat,
  /// The task is finished after so many polls.
  pub max_polls: nat,
  /// In so many ticks of its owner, a task is woken that waits for another task or thread, or for a socket of another worker.
  pub max_wake_ticks: nat,
  /// After so many, the reactor sees that the time of a timer has come.
  pub max_timer_ticks: nat,
  /// After so many, the reactor hears that a socket is ready.
  pub max_io_ticks: nat,
}

pub ghost struct RuntimeState {
  pub workers: Seq<Worker>,
  /// What each task did in its polls, on whatever worker.
  /// PLANNED: one source of task IDs for the whole runtime. Today each worker numbers its tasks on its own.
  pub tasks: Map<TaskId, TaskLog>,
  /// Operation i of a task on a timer or socket is event `events[(tid, i)].1` in the reactor's log of worker `events[(tid, i)].0`.
  pub events: Map<(TaskId, int), (WorkerId, int)>,
  pub limits: Limits,
}

/// The states of a run, one after the other.
pub type Run = Seq<RuntimeState>;

impl RuntimeState {
  pub open spec fn has_worker(self, w: WorkerId) -> bool {
    0 <= w < self.workers.len()
  }
}

// === The queue of a worker ===

pub open spec fn after_all(q: Seq<TaskId>, events: Seq<QueueEvent>) -> Seq<TaskId>
  decreases events.len(),
{
  if events.len() == 0 { q } else { queue_after(after_all(q, events.drop_last()), events.last()) }
}

/// The queue as it is now, front first: what the worker saw, without what it has taken for its poll, and then what is new.
pub open spec fn waiting(w: Worker) -> Seq<TaskId> {
  after_all(drop_n(fifo_queue_at(w.log, w.log.len() as int), w.taken), w.queue.skip(copied(w.log).len() as int))
}

/// The worker's last event is a steal. So it now polls the first stolen task.
pub open spec fn has_just_stolen(w: Worker) -> bool {
  w.log.len() > 0 && is_theft(w.log.last())
}

pub open spec fn polls_now(w: Worker) -> bool {
  w.taken > 0 || has_just_stolen(w)
}

/// The worker polls tid now. Or it skips tid, as tid has finished.
pub open spec fn has_in_hand(w: Worker, tid: TaskId) -> bool {
  ||| exists |k: int| 0 <= k < w.taken && k < fifo_queue_at(w.log, w.log.len() as int).len()
        && #[trigger] fifo_queue_at(w.log, w.log.len() as int)[k] == tid
  ||| w.log.len() > 0 && (w.log.last() matches ExecutorEvent::Queue(QueueEvent::StolenFrom { first, .. }) && first == tid)
}

// === The owner of a task ===

/// tid came to this queue, as a new task or by a steal, and nobody has stolen it since.
pub open spec fn came_to_stay(q: Seq<QueueEvent>, tid: TaskId) -> bool
  decreases q.len(),
{
  if q.len() == 0 {
    false
  } else {
    let before = came_to_stay(q.drop_last(), tid);
    match q.last() {
      QueueEvent::Joined(j) => before || j.id == tid && j.how is Spawned,
      QueueEvent::StolenFrom { first, rest, .. } => before || first == tid || rest.contains(tid),
      QueueEvent::StolenBy { ids, .. } => before && !ids.contains(tid),
      QueueEvent::FoundEmpty => before,
    }
  }
}

/// The worker owns tid from when tid came to it until somebody steals it. The thief owns it from then on, also while it still carries it.
pub open spec fn owns(w: Worker, tid: TaskId) -> bool {
  came_to_stay(w.queue, tid) || w.carries.contains(tid)
}

pub open spec fn has_one_owner(s: RuntimeState, tid: TaskId) -> bool {
  &&& exists |w: WorkerId| #[trigger] s.has_worker(w) && owns(s.workers[w], tid)
  &&& forall |v: WorkerId, w: WorkerId| #[trigger] s.has_worker(v) && #[trigger] s.has_worker(w)
        && owns(s.workers[v], tid) && owns(s.workers[w], tid) ==> v == w
}

/// The step to state j is that w begins a tick.
pub open spec fn begins_at(run: Run, w: WorkerId, j: int) -> bool {
  let (l, l2) = (run[j - 1].workers[w].log, run[j].workers[w].log);
  0 < j < run.len() && l2.len() == l.len() + 1 && is_tick_begin(l2.last())
}

/// How many ticks the owner of tid has begun up to state j, whoever it was at each moment. If the owner hangs, this number stands still.
pub open spec fn ticks_of_task(run: Run, tid: TaskId, j: int) -> nat
  decreases j,
{
  if j <= 0 {
    0
  } else {
    ticks_of_task(run, tid, j - 1) + if owner_begins(run, tid, j) { 1nat } else { 0 }
  }
}

pub open spec fn owner_begins(run: Run, tid: TaskId, j: int) -> bool {
  exists |w: WorkerId| #[trigger] run[j].has_worker(w) && owns(run[j].workers[w], tid) && begins_at(run, w, j)
}

// === Where a task is ===

/// The worker owns tid and has it: in its queue, stolen and not put down yet, or in a poll.
pub open spec fn has_task(w: Worker, tid: TaskId) -> bool {
  owns(w, tid) && (waiting(w).contains(tid) || w.carries.contains(tid) || has_in_hand(w, tid))
}

/// Its owner has tid.
pub open spec fn is_somewhere(s: RuntimeState, tid: TaskId) -> bool {
  exists |w: WorkerId| #[trigger] s.has_worker(w) && has_task(s.workers[w], tid)
}

pub open spec fn was_polled(s: RuntimeState, tid: TaskId) -> bool {
  exists |w: WorkerId| #[trigger] s.has_worker(w) && has_poll_for_id(s.workers[w].log, tid)
}

/// Some worker polled tid, and the poll ended with its result.
pub open spec fn is_finished(s: RuntimeState, tid: TaskId) -> bool {
  exists |w: WorkerId, i: int| s.has_worker(w) && #[trigger] is_poll_ready_for_id_at(s.workers[w].log, i, tid)
}

/// tid was polled, has not finished, and nobody has woken it since.
pub open spec fn is_idle(s: RuntimeState, tid: TaskId) -> bool {
  was_polled(s, tid) && !is_finished(s, tid) && !is_somewhere(s, tid)
}

/// From state i to state j, tid was idle.
pub open spec fn is_idle_from(run: Run, tid: TaskId, i: int, j: int) -> bool {
  0 <= i <= j < run.len() && forall |k: int| i <= k <= j ==> is_idle(#[trigger] run[k], tid)
}

/// The number of polls of tid on the first n workers.
pub open spec fn n_polls_on(s: RuntimeState, tid: TaskId, n: nat) -> nat
  decreases n,
{
  if n == 0 {
    0
  } else {
    n_polls_on(s, tid, (n - 1) as nat) + crate::composed::spec::assumptions::count_polls_for_tid(s.workers[n - 1].log, tid)
  }
}

pub open spec fn n_polls(s: RuntimeState, tid: TaskId) -> nat {
  n_polls_on(s, tid, s.workers.len())
}

}
