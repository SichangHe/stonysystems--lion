use vstd::prelude::*;
use crate::reactor::spec::log::Log as ReactorLog;
use crate::stealing::spec::events::*;
use crate::utilities::spec::log as task_log;
use crate::utilities::spec::log::Log as TaskLog;

// A runtime with any number of workers, and where a task is in it.

verus! {

pub ghost struct WorkerLogs {
  pub queue: QueueLog,
  pub worker: WorkerLog,
  /// Each worker has its own reactor.
  pub reactor: ReactorLog,
}

/// Numbers that stay the same all along a run. The theorem is stated for any of them.
pub ghost struct Limits {
  /// How many turns a tick has.
  pub per_tick: nat,
  /// At most so many tasks wait in a queue while our task is in it.
  pub max_queue: nat,
  /// The task is finished after so many polls.
  pub max_polls: nat,
  /// At most so many steals of the task between two polls.
  pub max_steals: nat,
  /// At most so many tasks are put before ours while it waits in one queue. By the design for now, as many as one steal takes.
  pub max_put_before: nat,
  /// So many ticks of its owner until a task that waits for another task or thread is back in the queue. Also
  /// the limit between a `Waking` and its `Joined`.
  pub max_wake_ticks: nat,
  /// So many rounds of the reactor until the clock shows the deadline of a timer of the task.
  pub max_timer_rounds: nat,
  /// So many until its socket is ready.
  pub max_io_rounds: nat,
}

/// The logs as they are at some moment. A worker may be anywhere in a tick then.
pub ghost struct RuntimeState {
  pub workers: Seq<WorkerLogs>,
  /// What each task did in its polls, on whatever worker.
  pub tasks: Map<TaskId, TaskLog>,
  /// Operation i of a task went to the reactor of worker `events[(tid, i)].0`, and is event `.1` in its log.
  pub events: Map<(TaskId, int), (Wid, int)>,
  pub limits: Limits,
}

impl RuntimeState {
  pub open spec fn has_worker(self, w: Wid) -> bool {
    0 <= w < self.workers.len()
  }
}

// === Where the task is ===
// By the rules it is in exactly one of these places: in a queue, in the hands of a thief, on its way into a queue, or
// with its owner, which polls it or did so last.

/// It waits in w's queue with k others before it.
pub open spec fn waits_at(s: RuntimeState, w: Wid, tid: TaskId, k: int) -> bool {
  let q = waiting(s.workers[w].queue);
  s.has_worker(w) && 0 <= k < q.len() && q[k].task == tid
}

pub open spec fn in_queue_of(s: RuntimeState, w: Wid, tid: TaskId) -> bool {
  exists |k: int| waits_at(s, w, tid, k)
}

pub open spec fn next_hop(e: Entry) -> Entry {
  Entry { hop: e.hop + 1, ..e }
}

pub open spec fn has_joined(q: QueueLog, entry: Entry) -> bool {
  exists |i: int| 0 <= i < q.len() && (#[trigger] q[i] matches QueueEvent::Joined { entry: e, .. } && e == entry)
}

/// Worker w took the entry out of a's queue, by event i of its log, and has not put the task into its own yet: a thief holds
/// one lock at a time.
pub open spec fn is_stolen_at(s: RuntimeState, w: Wid, tid: TaskId, a: Wid, i: int) -> bool {
  &&& s.has_worker(a) && 0 <= i < s.workers[a].queue.len()
  &&& s.workers[a].queue[i] matches QueueEvent::StolenBy { entry, thief }
        && thief == w && entry.task == tid && !has_joined(s.workers[w].queue, next_hop(entry))
}

pub open spec fn in_hands_of(s: RuntimeState, w: Wid, tid: TaskId) -> bool {
  s.has_worker(w) && exists |a: Wid, i: int| is_stolen_at(s, w, tid, a, i)
}

pub open spec fn was_woken(q: QueueLog, tid: TaskId, turn: nat) -> bool {
  q.contains(QueueEvent::Waking { task: tid, turn })
}

pub open spec fn joined_woken(q: QueueLog, tid: TaskId, turn: nat) -> bool {
  exists |i: int| 0 <= i < q.len() && (#[trigger] q[i] matches QueueEvent::Joined { entry, how: How::Woken, .. }
    && entry == (Entry { task: tid, turn, hop: 0 }))
}

/// A thread won its wake and will put it into w's queue.
pub open spec fn on_its_way_to(s: RuntimeState, w: Wid, tid: TaskId, turn: nat) -> bool {
  let q = s.workers[w].queue;
  s.has_worker(w) && was_woken(q, tid, turn) && !joined_woken(q, tid, turn)
}

/// By event i, w took it out for poll number `turn`.
pub open spec fn is_taken_at(q: QueueLog, i: int, tid: TaskId, turn: nat) -> bool {
  0 <= i < q.len() && (q[i] matches QueueEvent::Taken(e) && e.task == tid && e.turn + 1 == turn)
}

/// It is with its owner w: w polls it, or did so last, and nobody has woken it since.
pub open spec fn is_with(s: RuntimeState, w: Wid, tid: TaskId, turn: nat) -> bool {
  let q = s.workers[w].queue;
  &&& s.has_worker(w)
  &&& exists |i: int| is_taken_at(q, i, tid, turn)
  &&& !was_woken(q, tid, turn)
}

pub open spec fn poll_ended(l: WorkerLog, i: int, tid: TaskId, turn: nat, ready: bool) -> bool {
  0 <= i < l.len() && l[i] == (WorkerEvent::Polled { task: tid, turn, ready })
}

/// Its last poll ended without a result, by event i of w's log, and nobody has woken it since.
pub open spec fn is_idle(s: RuntimeState, w: Wid, tid: TaskId, turn: nat, i: int) -> bool {
  is_with(s, w, tid, turn) && poll_ended(s.workers[w].worker, i, tid, turn, false)
}

pub open spec fn is_finished(s: RuntimeState, tid: TaskId) -> bool {
  exists |w: Wid, i: int, turn: nat| s.has_worker(w) && #[trigger] poll_ended(s.workers[w].worker, i, tid, turn, true)
}

// === What an idle task waits for ===

/// It waits for a timer or a socket since operation t of its log.
pub open spec fn waits_since(l: TaskLog, t: int) -> bool {
  let last = l.len() - 1;
  task_log::waits_for_timer(l, t, last) || task_log::waits_for_socket(l, t, true, last) || task_log::waits_for_socket(l, t, false, last)
}

/// It waits for a timer or a socket that belongs to the reactor of w.
pub open spec fn waits_for_reactor_of(s: RuntimeState, w: Wid, tid: TaskId) -> bool {
  exists |t: int| #[trigger] waits_since(s.tasks[tid], t) && s.events[(tid, t)].0 == w
}

pub open spec fn waits_for_a_reactor(s: RuntimeState, tid: TaskId) -> bool {
  exists |t: int| #[trigger] waits_since(s.tasks[tid], t)
}

}
