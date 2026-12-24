use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use crate::composed::spec::alignment::{is_event_of, task_log_ends_with_pending, waits_since};
#[cfg(verus_keep_ghost)]
use crate::composed::spec::assumptions::{got_ready_since, waker_stays};
use crate::composed::spec::types::TaskId;
#[cfg(verus_keep_ghost)]
use crate::composed::spec::wakes::{socket_waker_called, timer_waker_called};
#[cfg(verus_keep_ghost)]
use crate::reactor::invariants::wake_on_expired::timer_not_deregistered_through;
#[cfg(verus_keep_ghost)]
use crate::reactor::spec::{events::get_register_timer_deadline, log::{Log as ReactorLog, max_timestamp_up_to}};
use crate::stealing::spec::state::*;
#[cfg(verus_keep_ghost)]
use crate::stealing::spec::steps::is_between_ticks;
#[cfg(verus_keep_ghost)]
use crate::utilities::invariants::wakeup_guarantee::utilities_inv;
#[cfg(verus_keep_ghost)]
use crate::utilities::spec::events::get_resource_id;
use crate::utilities::spec::log as task_log;

// What is ASSUMED of threads, the system and the program, all along the run: eight things.
//
// Nothing is assumed of how fast a worker is. If the owner of tid hangs, its ticks are not counted any more, so the theorem says nothing.
// Other workers may hang, too, unless tid waits for a socket of theirs (number 6). But no worker may end: if one does, by a panic for example, the theorem says nothing of any task
// from then on (`keeps_the_rules`). All limits count ticks of the owner of tid.

verus! {

// === 1 and 2. The program ===

/// tid is finished after so many polls, on whatever workers.
pub open spec fn polls_are_limited(s: RuntimeState, tid: TaskId) -> bool {
  n_polls(s, tid) >= s.limits.max_polls ==> is_finished(s, tid)
}

/// The code has no such limit. Asked only of a queue in which tid waits, and of a thief that carries tid.
pub open spec fn queues_are_limited(s: RuntimeState, tid: TaskId) -> bool {
  forall |w: WorkerId| #[trigger] s.has_worker(w) ==> {
    &&& waiting(s.workers[w]).contains(tid) ==> waiting(s.workers[w]).len() <= s.limits.max_local_q
    &&& s.workers[w].carries.contains(tid) ==> s.workers[w].carries.len() <= s.limits.max_local_q
  }
}

// === 3 and 4. Timers and sockets ===

/// Operation t of tid was on a timer or socket of its owner's reactor. If not, it was on one of another worker: number 6 is about those.
pub open spec fn is_at_owner(s: RuntimeState, tid: TaskId, t: int) -> bool {
  get_resource_id(s.tasks[tid][t]) matches Some(id) && s.has_worker(id.worker) && owns(s.workers[id.worker], tid)
}

/// While tid waits for a timer or a socket of its owner, the log of that reactor shows this wait. An idle task is not stolen, so its owner
/// stays. Only what tid asked for in its last poll counts as a wait. Each poll of a timer sets it anew at the owner, so tid never waits for a
/// timer of another worker.
///
/// NOT COVERED:
/// - a wait for a socket of the owner that this log does not show, as for the second of two tasks that read from one socket. Its waker is in
///   a list (`Waiters` in lion-utility).
/// - a task that waits for a quiet socket of its owner and a busy one of another worker, as a proxy may. Only the wait at the owner counts,
///   and number 4 fails.
pub open spec fn waits_have_events(s: RuntimeState, tid: TaskId) -> bool {
  let l = s.tasks[tid];
  forall |t: int| #[trigger] waits_since(l, t) && is_at_owner(s, tid, t) ==> {
    let (w, r) = s.events[(tid, t)];
    &&& s.events.contains_key((tid, t)) && w == get_resource_id(l[t])->0.worker
    &&& 0 <= r < s.workers[w].reactor.len() && is_event_of(s.workers[w].reactor[r], l[t])
  }
}

/// The reactor looked at the clock, and the time of the timer that was set at r had come.
pub open spec fn saw_its_time(l: ReactorLog, r: int) -> bool {
  get_register_timer_deadline(l[r]) <= max_timestamp_up_to(l, l.len() as int)
}

/// While tid waits for a timer of its owner, nobody takes it away. Its time comes in time: at the end of each tick after
/// `max_timer_ticks`, the reactor has seen it. Once the timer has woken tid, nothing is asked any more.
pub open spec fn timers_behave(run: Run, tid: TaskId) -> bool {
  forall |i: int, j: int, t: int| #[trigger] is_idle_from(run, tid, i, j)
    && #[trigger] task_log::waits_for_timer(run[i].tasks[tid], t, run[i].tasks[tid].len() - 1) && is_at_owner(run[i], tid, t) ==> {
      let (w, r) = run[i].events[(tid, t)];
      let l = run[j].workers[w].reactor;
      ||| timer_waker_called(l, r)
      ||| timer_not_deregistered_through(l, r, l.len() as int)
            && (after_ticks(run, tid, i, j, run[0].limits.max_timer_ticks) && is_between_ticks(run[j].workers[w]) ==> saw_its_time(l, r))
    }
}

/// While tid waits for a socket of its owner, its waker for that direction stays. The socket is ready in time: at the end of each tick after
/// `max_io_ticks`, the reactor has heard it.
pub open spec fn sockets_behave(run: Run, tid: TaskId) -> bool {
  forall |i: int, j: int, t: int, reading: bool| #[trigger] is_idle_from(run, tid, i, j)
    && #[trigger] task_log::waits_for_socket(run[i].tasks[tid], t, reading, run[i].tasks[tid].len() - 1) && is_at_owner(run[i], tid, t) ==> {
      let (w, r) = run[i].events[(tid, t)];
      let l = run[j].workers[w].reactor;
      ||| socket_waker_called(l, r)
      ||| waker_stays(l, r, reading)
            && (after_ticks(run, tid, i, j, run[0].limits.max_io_ticks) && is_between_ticks(run[j].workers[w])
              ==> got_ready_since(l, r, reading))
    }
}

/// From state i to state j, the owner of tid has begun n ticks or more.
pub open spec fn after_ticks(run: Run, tid: TaskId, i: int, j: int, n: nat) -> bool {
  ticks_of_task(run, tid, j) >= ticks_of_task(run, tid, i) + n
}

// === 5 and 6. Wakes ===

/// The reactor of its owner called the waker of tid, or tid yielded in its last poll.
pub open spec fn waker_was_called(s: RuntimeState, tid: TaskId) -> bool {
  let l = s.tasks[tid];
  let last = l.len() - 1;
  ||| task_log::has_defer_in_current_poll(l, last)
  ||| exists |t: int| #[trigger] task_log::waits_for_timer(l, t, last) && is_at_owner(s, tid, t)
        && timer_waker_called(s.workers[s.events[(tid, t)].0].reactor, s.events[(tid, t)].1)
  ||| exists |t: int, reading: bool| #[trigger] task_log::waits_for_socket(l, t, reading, last) && is_at_owner(s, tid, t)
        && socket_waker_called(s.workers[s.events[(tid, t)].0].reactor, s.events[(tid, t)].1)
}

/// If the waker of tid was called, tid is not idle any more when its owner begins its next tick. The reactor calls it inside a tick, and
/// the call ends when tid is in the queue.
pub open spec fn called_wakers_wake(run: Run, tid: TaskId) -> bool {
  forall |i: int, j: int| #[trigger] is_idle_from(run, tid, i, j) && waker_was_called(run[i], tid)
    ==> !after_ticks(run, tid, i, j, 1)
}

/// In its last poll tid asked for a wake, but not at the reactor of its owner, and it did not yield. So it waits for another task or
/// thread, or for a socket of another worker.
pub open spec fn waits_only_elsewhere(s: RuntimeState, tid: TaskId) -> bool {
  let l = s.tasks[tid];
  &&& task_log::has_active_wakeup_source(l, l.len() - 1) && !task_log::has_defer_in_current_poll(l, l.len() - 1)
  &&& forall |t: int| #[trigger] waits_since(l, t) ==> !is_at_owner(s, tid, t)
}

/// If tid waits only elsewhere, somebody wakes it in time. If it waits at its owner, too, the theorem uses that wait, and asks nothing here.
///
/// For a socket of another worker this is ASSUMED of Lion's own code, too, not proven: that worker goes on, hears that the socket is
/// ready, and wakes all in the socket's list (`Waiters` in lion-utility). Only tests check it.
pub open spec fn somebody_wakes_in_time(run: Run, tid: TaskId) -> bool {
  forall |i: int, j: int| #[trigger] is_idle_from(run, tid, i, j) && waits_only_elsewhere(run[i], tid)
    ==> !after_ticks(run, tid, i, j, run[0].limits.max_wake_ticks)
}

// === 7 and 8. The logs fit together, and tid has asked for a wake ===
//
// Number 7 has one more part, in `worker_ok` in `steps.rs`: the reactor really runs in each tick, once.

pub open spec fn task_log_fits(s: RuntimeState, tid: TaskId) -> bool {
  is_idle(s, tid) ==> {
    &&& s.tasks.contains_key(tid) && task_log_ends_with_pending(s.tasks[tid])
    &&& waits_have_events(s, tid)
    // PROVEN in lion-utility for each kind of handle: a poll that ends Pending has asked for a wake. NOT COVERED, and not in the
    // original Lion either, also with one worker: a poll that asks for nothing new, as with `FuturesUnordered`, which polls only the woken
    // futures of a task.
    &&& utilities_inv(s.tasks[tid])
  }
}

/// A task does something only while it is polled.
pub open spec fn idle_tasks_do_nothing(run: Run, tid: TaskId) -> bool {
  forall |i: int, j: int| #[trigger] is_idle_from(run, tid, i, j) ==> run[j].tasks[tid] == run[i].tasks[tid]
}

pub open spec fn environment_ok(run: Run, tid: TaskId) -> bool {
  &&& timers_behave(run, tid) && sockets_behave(run, tid)
  &&& called_wakers_wake(run, tid) && somebody_wakes_in_time(run, tid)
  &&& idle_tasks_do_nothing(run, tid)
  &&& forall |i: int| 0 <= i < run.len() ==> {
    &&& polls_are_limited(#[trigger] run[i], tid) && queues_are_limited(run[i], tid)
    &&& task_log_fits(run[i], tid)
  }
}

}
