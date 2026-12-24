use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use crate::composed::spec::assumptions::{got_ready_since, waker_stays};
#[cfg(verus_keep_ghost)]
use crate::composed::spec::wakes::{socket_waker_called, timer_waker_called, waits_only_for_task_wake};
#[cfg(verus_keep_ghost)]
use crate::reactor::contracts::bounded_io_wakeup::count_poll_events_in_range;
#[cfg(verus_keep_ghost)]
use crate::reactor::invariants::wake_on_expired::timer_not_deregistered_through;
#[cfg(verus_keep_ghost)]
use crate::reactor::proof::timer_liveness::deadline_comes_within;
use crate::stealing::spec::events::*;
use crate::stealing::spec::state::*;
use crate::utilities::spec::log as task_log;

// What is assumed of threads, the system and the program, at every state of the run. ASSUMED, but for the two limits on
// steals: they are TO PROVE of the design.

verus! {

/// Whoever won the wake of tid puts it into the queue in time. Counted in ticks of the owner, from the place where its own
/// log names the `Waking`.
pub open spec fn woken_task_joins_in_time(s: RuntimeState, tid: TaskId) -> bool {
  forall |w: Wid, turn: nat, i: int| #[trigger] on_its_way_to(s, w, tid, turn) && 0 <= i < s.workers[w].worker.len()
    && #[trigger] s.workers[w].worker[i] == WorkerEvent::Saw(QueueEvent::Waking { task: tid, turn })
    ==> ticks_since(s.workers[w].worker, i) < s.limits.max_wake_ticks
}

/// If tid waits only for another task or thread, then somebody wakes it, and it is in the queue in time. Counted in
/// ticks of the owner, from its last poll.
pub open spec fn somebody_wakes_in_time(s: RuntimeState, tid: TaskId) -> bool {
  forall |w: Wid, turn: nat, i: int| #[trigger] poll_ended(s.workers[w].worker, i, tid, turn, false)
    && (is_with(s, w, tid, turn) || on_its_way_to(s, w, tid, turn)) && waits_only_for_task_wake(s.tasks[tid])
    ==> ticks_since(s.workers[w].worker, i) < s.limits.max_wake_ticks
}

/// Of the program, as the code has no such limit. Asked only of the queue in which tid waits.
pub open spec fn queue_is_limited(s: RuntimeState, tid: TaskId) -> bool {
  forall |w: Wid| #[trigger] in_queue_of(s, w, tid) ==> waiting(s.workers[w].queue).len() <= s.limits.max_queue
}

/// TO PROVE of the design: a task is not stolen for ever without a poll. The design for now: a thief takes from the front, puts
/// what it stole BEFORE all others in its queue, in order, and runs the first at once, all in one hold of its lock. Then each
/// steal takes at least one task away from before ours. So the limit is the number of tasks that were before it or
/// overtook it, plus one.
/// To put them at the back is not enough: tasks may have come into the thief's queue since it was empty, so ours may move
/// back with a steal, again and again.
pub open spec fn steals_are_limited(s: RuntimeState, tid: TaskId) -> bool {
  forall |w: Wid, k: int| #[trigger] waits_at(s, w, tid, k) ==> waiting(s.workers[w].queue)[k].hop <= s.limits.max_steals
}

/// TO PROVE of the design: not too many tasks are put before ours while it waits. New and woken tasks go to the back. A
/// worker steals only after it found its queue empty, and once at most until it finds it empty again. So only one steal
/// can do this, the one that had begun when ours came. The runtime has a limit for the tasks of one steal, and that is the
/// limit here, too.
pub open spec fn overtaking_is_limited(s: RuntimeState, tid: TaskId) -> bool {
  forall |w: Wid, k: int| #[trigger] waits_at(s, w, tid, k)
    ==> n_put_before(s.workers[w].queue, waiting(s.workers[w].queue)[k]) <= s.limits.max_put_before
}

/// tid is finished after so many polls.
pub open spec fn polls_are_limited(s: RuntimeState, tid: TaskId) -> bool {
  forall |w: Wid, i: int, turn: nat| s.has_worker(w) && #[trigger] poll_ended(s.workers[w].worker, i, tid, turn, false)
    ==> turn < s.limits.max_polls
}

/// Nobody takes the timer or socket away while tid waits for it, and it comes within so many rounds of the reactor that
/// has it. Once it has woken tid, nothing is asked any more.
pub open spec fn timers_and_sockets_behave(s: RuntimeState, tid: TaskId) -> bool {
  let log = s.tasks[tid];
  let last = log.len() - 1;
  (exists |w: Wid, turn: nat, i: int| is_idle(s, w, tid, turn, i)) ==> {
    &&& forall |t: int| #[trigger] task_log::waits_for_timer(log, t, last) ==> {
      let (w, r) = s.events[(tid, t)];
      let l = s.workers[w].reactor;
      timer_waker_called(l, r)
        || timer_not_deregistered_through(l, r, l.len() as int) && deadline_comes_within(l, r, s.limits.max_timer_rounds)
    }
    &&& forall |t: int, reading: bool| #[trigger] task_log::waits_for_socket(log, t, reading, last) ==> {
      let (w, r) = s.events[(tid, t)];
      let l = s.workers[w].reactor;
      socket_waker_called(l, r) || waker_stays(l, r, reading)
        && (count_poll_events_in_range(l, r, l.len() as int) >= s.limits.max_io_rounds ==> got_ready_since(l, r, reading))
    }
  }
}

pub open spec fn environment_ok(s: RuntimeState, tid: TaskId) -> bool {
  &&& woken_task_joins_in_time(s, tid)
  &&& somebody_wakes_in_time(s, tid)
  &&& queue_is_limited(s, tid)
  &&& steals_are_limited(s, tid)
  &&& overtaking_is_limited(s, tid)
  &&& polls_are_limited(s, tid)
  &&& timers_and_sockets_behave(s, tid)
}

}
