use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use crate::composed::spec::runtime::copied;
use crate::composed::spec::types::TaskId;
#[cfg(verus_keep_ghost)]
use crate::composed::spec::state::task_logs_grow;
#[cfg(verus_keep_ghost)]
use crate::executor::invariants::{executor_action_safety_inv, fifo_task_selection::fifo_queue_at, tick_has_all_turns::tick_has_all_turns};
use crate::executor::spec::events::*;
use crate::executor::spec::log::*;
#[cfg(verus_keep_ghost)]
use crate::framework::action_safety::action_safety_satisfied;
#[cfg(verus_keep_ghost)]
use crate::reactor::invariants::reactor_inv;
use crate::stealing::spec::state::*;

// What the code does, in small steps. A step changes at most one queue, in one hold of its lock. So steals come one after the other.
//
// The code steals now, but that it does only these steps is not proven as a whole. lion-executor proves the rules of the logs, at the end
// of each tick, and most of the single steps. What is missing is named in TCB_and_limitations.md, under "What the proof about steals covers".
// PROVEN there, as a part of it: each steal in a thief's log is in the victim's, too, with the same tasks.

verus! {

pub ghost enum Step {
  /// No queue changes. Anything else may go on.
  Other,
  /// Any thread puts a task at the back of w's queue.
  Joins { w: WorkerId, task: Joined },
  /// The thief takes the first n tasks out of the victim's queue.
  Steals { thief: WorkerId, victim: WorkerId, n: nat },
  /// It keeps the first of them for its poll, and puts the others before all in its own queue. Nothing here says that `victim` is the
  /// worker that was robbed. The theorem does not need it, but the code must log the right one (`same_steal` in `one_steal.rs`).
  PutsDown { thief: WorkerId, victim: WorkerId },
  /// w takes the first n entries out of its queue for a poll. When the poll is logged, the rules of the log ask that all but the last were of
  /// finished tasks.
  Takes { w: WorkerId, n: nat },
  /// w copies the next new event of its queue.
  Copies { w: WorkerId },
  /// w logs something of its own: a tick begins or ends, a poll has ended, it slept, or it found its queue empty.
  Logs { w: WorkerId, e: ExecutorEvent },
}

/// The same, but its reactor may have done something.
pub open spec fn same_queue(a: Worker, b: Worker) -> bool {
  b == Worker { reactor: b.reactor, ..a }
}

/// Only worker w changed, and it is now like `new`.
pub open spec fn only(s: RuntimeState, s2: RuntimeState, w: WorkerId, new: Worker) -> bool {
  &&& s.has_worker(w) && same_queue(new, s2.workers[w])
  &&& forall |v: WorkerId| #[trigger] s.has_worker(v) && v != w ==> same_queue(s.workers[v], s2.workers[v])
}

pub open spec fn has_seen_all(w: Worker) -> bool {
  copied(w.log) == w.queue
}

/// It neither polls nor carries anything.
pub open spec fn is_free(w: Worker) -> bool {
  !polls_now(w) && w.carries.len() == 0
}

/// In this tick it found its queue empty, and has not stolen since.
pub open spec fn may_steal(l: Log) -> bool {
  exists |p: int| #[trigger] is_found_empty_at(l, p)
    && forall |k: int| p < k < l.len() ==> !is_tick_begin(#[trigger] l[k]) && !is_theft(l[k])
}

/// The worker may log e now.
pub open spec fn may_log(w: Worker, e: ExecutorEvent) -> bool {
  if is_poll_task(e) {
    // After a steal, the next event is the poll of the first stolen task.
    &&& polls_now(w) && get_poll_consumed(e) == w.taken
    &&& has_just_stolen(w) ==> get_poll_task_id(e) == w.log.last()->Queue_0->StolenFrom_first
  } else {
    &&& is_free(w) && !is_news(e)
    &&& is_found_empty(e) ==> has_seen_all(w) && waiting(w).len() == 0
    // The next tick begins right after the last one.
    &&& is_tick_begin(e) ==> is_between_ticks(w)
  }
}

/// The worker owns tid, and neither polls nor carries it. A task that is woken during its poll joins the queue when the poll ends, in the
/// hold in which the poll is logged. So no thief finds it before.
pub open spec fn may_be_stolen(w: Worker, tid: TaskId) -> bool {
  came_to_stay(w.queue, tid) && !w.carries.contains(tid) && !has_in_hand(w, tid)
}

pub open spec fn is_between_ticks(w: Worker) -> bool {
  w.log.len() == 0 || is_tick_end(w.log.last())
}

pub open spec fn does(s: RuntimeState, s2: RuntimeState, step: Step) -> bool {
  match step {
    Step::Other => forall |v: WorkerId| #[trigger] s.has_worker(v) ==> same_queue(s.workers[v], s2.workers[v]),
    Step::Joins { w, task } => {
      let a = s.workers[w];
      // A new task has no owner yet. A woken one joins only the queue of its owner. The proof does not use this:
      // a wake that went elsewhere would break assumption 5 or 6.
      &&& match task.how {
        How::Spawned => forall |v: WorkerId| #[trigger] s.has_worker(v) ==> !owns(s.workers[v], task.id),
        How::Woken => owns(a, task.id),
      }
      &&& only(s, s2, w, Worker { queue: a.queue.push(QueueEvent::Joined(task)), ..a })
    },
    Step::Steals { thief, victim, n } => {
      let (a, b) = (s.workers[victim], s.workers[thief]);
      let ids = waiting(a).take(n as int);
      &&& s.has_worker(thief) && s.has_worker(victim) && thief != victim
      &&& is_free(b) && may_steal(b.log)
      &&& 1 <= n <= waiting(a).len()
      &&& forall |tid: TaskId| #[trigger] ids.contains(tid) ==> may_be_stolen(a, tid)
      &&& same_queue(Worker { queue: a.queue.push(QueueEvent::StolenBy { ids, thief }), ..a }, s2.workers[victim])
      &&& same_queue(Worker { carries: ids, ..b }, s2.workers[thief])
      &&& forall |v: WorkerId| #[trigger] s.has_worker(v) && v != thief && v != victim ==> same_queue(s.workers[v], s2.workers[v])
    },
    Step::PutsDown { thief, victim } => {
      let b = s.workers[thief];
      let e = QueueEvent::StolenFrom { first: b.carries[0], rest: b.carries.skip(1), victim };
      &&& b.carries.len() >= 1 && !polls_now(b) && has_seen_all(b)
      &&& only(s, s2, thief, Worker {
        queue: b.queue.push(e), log: b.log.push(ExecutorEvent::Queue(e)), carries: Seq::empty(), ..b })
    },
    Step::Takes { w, n } => {
      let a = s.workers[w];
      &&& is_free(a) && has_seen_all(a) && 1 <= n <= waiting(a).len()
      &&& only(s, s2, w, Worker { taken: n, ..a })
    },
    Step::Copies { w } => {
      let a = s.workers[w];
      let seen = copied(a.log).len() as int;
      &&& !polls_now(a) && seen < a.queue.len()
      &&& only(s, s2, w, Worker { log: a.log.push(ExecutorEvent::Queue(a.queue[seen])), ..a })
    },
    Step::Logs { w, e } => {
      let a = s.workers[w];
      &&& may_log(a, e)
      &&& only(s, s2, w, Worker { log: a.log.push(e), taken: 0, ..a })
    },
  }
}

/// Nothing is ever removed from a log.
pub open spec fn only_grows(s: RuntimeState, s2: RuntimeState) -> bool {
  &&& s2.workers.len() == s.workers.len() && s2.limits == s.limits
  &&& forall |w: WorkerId| #[trigger] s.has_worker(w) ==> s.workers[w].reactor.is_prefix_of(s2.workers[w].reactor)
  &&& task_logs_grow(s.tasks, s2.tasks)
  &&& forall |k: (TaskId, int)| #[trigger] s.events.contains_key(k) ==> s2.events.contains_key(k) && s2.events[k] == s.events[k]
}

pub open spec fn one_step(s: RuntimeState, s2: RuntimeState) -> bool {
  only_grows(s, s2) && exists |step: Step| #[trigger] does(s, s2, step)
}

// === What holds of each worker at every moment ===

pub open spec fn worker_ok(w: Worker, per_tick: nat) -> bool {
  // The worker's copy is the start of the queue's log.
  &&& copied(w.log).is_prefix_of(w.queue)
  &&& forall |i: int| 0 <= i < w.queue.len() ==> !(#[trigger] w.queue[i] is FoundEmpty)
  // Its own steals are never new to it: it copies each in the hold in which it puts the tasks down.
  &&& forall |i: int| copied(w.log).len() <= i < w.queue.len() ==> !(#[trigger] w.queue[i] is StolenFrom)
  // PROVEN in lion-executor for the end of each tick. Each rule looks only back from one event, so it holds at any moment before, too.
  &&& executor_action_safety_inv(w.log)
  &&& action_safety_satisfied(tick_has_all_turns(per_tick), w.log)
  // PROVEN in lion-reactor for the end of each park. ASSUMED, number 7 in `assumptions.rs`: the reactor parks once in each tick, so
  // not between two ticks.
  &&& is_between_ticks(w) ==> reactor_inv(w.reactor)
  &&& w.taken > 0 ==> w.carries.len() == 0 && !has_just_stolen(w) && w.taken <= fifo_queue_at(w.log, w.log.len() as int).len()
  &&& w.carries.len() > 0 ==> may_steal(w.log)
}

/// The run does only what the code does. It is over before any worker ends, also if only one does: that takes all tasks out of
/// its queue at once.
pub open spec fn keeps_the_rules(run: Run) -> bool {
  &&& run.len() > 0 && run[0].limits.per_tick >= 1
  &&& forall |i: int, w: WorkerId| 0 <= i < run.len() && #[trigger] run[i].has_worker(w)
        ==> worker_ok(run[i].workers[w], run[0].limits.per_tick)
  &&& forall |i: int| #![trigger run[i]] 0 <= i < run.len() - 1 ==> one_step(run[i], run[i + 1])
}

}
