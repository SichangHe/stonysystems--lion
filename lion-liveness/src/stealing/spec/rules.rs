use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use crate::composed::spec::alignment::{is_event_of, task_log_ends_with_pending};
#[cfg(verus_keep_ghost)]
use crate::composed::spec::state::is_task_log_prefix;
#[cfg(verus_keep_ghost)]
use crate::reactor::{invariants::reactor_inv, reactor_progress};
use crate::reactor::spec::log::Log as ReactorLog;
use crate::stealing::spec::events::*;
use crate::stealing::spec::state::*;
#[cfg(verus_keep_ghost)]
use crate::utilities::invariants::wakeup_guarantee::utilities_inv;

// What the code has to keep to. None of this says when a worker steals, from whom, how many tasks, which ones, or where in its
// queue it puts them. All that the theorem needs of these choices is in `assumptions::steals_are_limited` and `overtaking_is_limited`.

verus! {

// === One queue ===

/// TO PROVE of the code. Event i of w's queue fits to what came before.
pub open spec fn queue_event_ok(s: RuntimeState, w: Wid, i: int) -> bool {
  let q = s.workers[w].queue;
  let now = waiting(q.take(i));
  match q[i] {
    // THE OWNER RULE: a wake sends the task to the worker that took it for its last poll.
    QueueEvent::Waking { task, turn } => exists |j: int| j < i && #[trigger] is_taken_at(q, j, task, turn),
    QueueEvent::Joined { entry, how: How::Spawned, ahead } => entry.turn == 0 && entry.hop == 0 && ahead == now.len(),
    QueueEvent::Joined { entry, how: How::Woken, ahead } => entry.hop == 0 && ahead == now.len() && was_woken(q.take(i), entry.task, entry.turn),
    QueueEvent::Joined { entry, how: How::StolenFrom(a), ahead } =>
      ahead <= now.len() && s.has_worker(a) && a != w && entry.hop >= 1 && s.workers[a].queue.contains(
        QueueEvent::StolenBy { entry: Entry { hop: (entry.hop - 1) as nat, ..entry }, thief: w }),
    // From any place in the queue.
    QueueEvent::StolenBy { entry, thief } => s.has_worker(thief) && thief != w && now.contains(entry),
    // The worker itself takes the first.
    QueueEvent::Taken(entry) => now.len() > 0 && now[0] == entry,
  }
}

pub open spec fn joins_at(s: RuntimeState, w: Wid, i: int, e: Entry) -> bool {
  &&& s.has_worker(w) && 0 <= i < s.workers[w].queue.len()
  &&& s.workers[w].queue[i] matches QueueEvent::Joined { entry, .. } && entry == e
}

/// TO PROVE of the code. No entry is used twice. So the ID of a task is unique, and a task is never in two places.
pub open spec fn entries_are_unique(s: RuntimeState) -> bool {
  forall |w: Wid, i: int, v: Wid, j: int, e: Entry| #[trigger] joins_at(s, w, i, e) && #[trigger] joins_at(s, v, j, e)
    ==> w == v && i == j
}

// === One worker ===

/// TO PROVE of the code. Event i of the worker's log fits to what came before.
pub open spec fn worker_event_ok(l: WorkerLog, per_tick: nat, i: int) -> bool {
  match l[i] {
    WorkerEvent::FoundEmpty => waiting(seen(l.take(i))).len() == 0,
    WorkerEvent::Polled { task, turn, .. } => exists |j: int| #[trigger] is_taken_at(seen(l.take(i)), j, task, turn),
    // A tick takes tasks until its turns are used up or the queue is empty, and all its polls have ended.
    WorkerEvent::TickEnd => exists |b: int| {
      &&& #[trigger] is_tick(l, b, i)
      &&& n_taken(l, b, i) >= per_tick || exists |j: int| b < j < i && #[trigger] l[j] is FoundEmpty
      &&& forall |j: int, task: TaskId, turn: nat| #[trigger] is_taken_at(seen(l.take(i)), j, task, turn) ==> poll_has_ended(l, task, turn)
    },
    _ => true,
  }
}

pub open spec fn poll_has_ended(l: WorkerLog, task: TaskId, turn: nat) -> bool {
  exists |i: int, ready: bool| #[trigger] poll_ended(l, i, task, turn, ready)
}

/// What holds of each worker, also of one that hangs.
pub open spec fn worker_ok(s: RuntimeState, w: Wid) -> bool {
  let l = s.workers[w];
  &&& forall |i: int| 0 <= i < l.queue.len() ==> #[trigger] queue_event_ok(s, w, i)
  &&& forall |i: int| 0 <= i < l.worker.len() ==> #[trigger] worker_event_ok(l.worker, s.limits.per_tick, i)
  &&& seen(l.worker).is_prefix_of(l.queue)
  // A finished task is not woken.
  &&& forall |i: int, tid: TaskId, turn: nat| #[trigger] poll_ended(l.worker, i, tid, turn, true) ==> !was_woken(l.queue, tid, turn)
  // PROVEN of the functions of the reactor. That the handles call only those is trusted.
  &&& reactor_inv(l.reactor)
}

pub open spec fn runtime_ok(s: RuntimeState) -> bool {
  &&& s.limits.per_tick >= 1
  &&& entries_are_unique(s)
  &&& forall |w: Wid| s.has_worker(w) ==> #[trigger] worker_ok(s, w)
}

// === From one moment to a later one ===

pub open spec fn worker_logs_grow(l: WorkerLogs, l2: WorkerLogs) -> bool {
  l.queue.is_prefix_of(l2.queue) && l.worker.is_prefix_of(l2.worker) && l.reactor.is_prefix_of(l2.reactor)
}

/// Nothing is ever removed from a log, and the numbers stay.
pub open spec fn logs_grow(s: RuntimeState, s2: RuntimeState) -> bool {
  &&& s2.workers.len() == s.workers.len() && s2.limits == s.limits
  &&& forall |w: Wid| s.has_worker(w) ==> worker_logs_grow(#[trigger] s.workers[w], s2.workers[w])
  &&& forall |tid: TaskId| #[trigger] s.tasks.contains_key(tid) ==>
        s2.tasks.contains_key(tid) && is_task_log_prefix(s.tasks[tid], s2.tasks[tid])
  &&& forall |k: (TaskId, int)| #[trigger] s.events.contains_key(k) ==> s2.events.contains_key(k) && s2.events[k] == s.events[k]
}

/// Between s and s2, w began a tick and ended it. A tick that had begun before s does not count.
pub open spec fn did_a_tick(s: RuntimeState, s2: RuntimeState, w: Wid) -> bool {
  exists |b: int, e: int| s.workers[w].worker.len() <= b && #[trigger] is_tick(s2.workers[w].worker, b, e)
}

pub open spec fn did_a_round(l: ReactorLog, l2: ReactorLog) -> bool {
  exists |a: ReactorLog, b: ReactorLog| l.is_prefix_of(a) && #[trigger] reactor_progress(a, b) && b.is_prefix_of(l2)
}

/// What a whole tick of w does besides its polls.
pub open spec fn tick_did_its_work(s: RuntimeState, s2: RuntimeState, w: Wid) -> bool {
  // TO PROVE of the code: the worker looks at its queue in every tick, so it sees all that was there before.
  &&& s.workers[w].queue.is_prefix_of(seen(s2.workers[w].worker))
  // TO PROVE of the code: a thief puts what it took into its queue in the same tick.
  &&& forall |tid: TaskId, a: Wid, i: int| #[trigger] is_stolen_at(s, w, tid, a, i) ==> !is_stolen_at(s2, w, tid, a, i)
  // ASSUMED: its reactor does a round. The code calls it once in each tick, but no proof links the logs of the two crates.
  &&& did_a_round(s.workers[w].reactor, s2.workers[w].reactor)
}

// === Our task ===

/// ASSUMED: what our task did fits to the logs of the workers and of the reactors. Of other tasks nothing is asked.
pub open spec fn task_logs_fit(s: RuntimeState, tid: TaskId) -> bool {
  forall |w: Wid, turn: nat, i: int| #[trigger] is_idle(s, w, tid, turn, i) ==> {
    &&& s.tasks.contains_key(tid) && task_log_ends_with_pending(s.tasks[tid])
    // PROVEN in lion-utility for each kind of handle: a poll that ends Pending has asked for a wake.
    &&& utilities_inv(s.tasks[tid])
    &&& forall |t: int| #[trigger] waits_since(s.tasks[tid], t) ==> wait_is_logged(s, tid, t)
  }
}

/// The reactor that has the timer or socket logged that our task waits for it. It may be the reactor of any worker. Only waits
/// count: if the task drops a socket or a timer, nothing is asked.
pub open spec fn wait_is_logged(s: RuntimeState, tid: TaskId, t: int) -> bool {
  let (w, r) = s.events[(tid, t)];
  &&& s.events.contains_key((tid, t))
  &&& s.has_worker(w) && 0 <= r < s.workers[w].reactor.len()
  &&& is_event_of(s.workers[w].reactor[r], s.tasks[tid][t])
}

}
