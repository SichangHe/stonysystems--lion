use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use crate::composed::spec::alignment::{is_event_of, task_log_ends_with_pending, waits_since};
#[cfg(verus_keep_ghost)]
use crate::composed::spec::assumptions::{got_ready_since, waker_stays};
use crate::composed::spec::types::TaskId;
#[cfg(verus_keep_ghost)]
use crate::composed::spec::wakes::{socket_waker_called, timer_waker_called, waits_only_for_task_wake};
use crate::executor::spec::log::is_tick_begin_at;
#[cfg(verus_keep_ghost)]
use crate::reactor::invariants::wake_on_expired::timer_not_deregistered_through;
#[cfg(verus_keep_ghost)]
use crate::reactor::spec::{events::get_register_timer_deadline, log::{Log as ReactorLog, max_timestamp_up_to}};
use crate::stealing::spec::state::*;
#[cfg(verus_keep_ghost)]
use crate::utilities::invariants::wakeup_guarantee::utilities_inv;
use crate::utilities::spec::log as task_log;

// What is ASSUMED of threads, the system and the program, all along the run.

verus! {

// === 1. No worker hangs ===

/// Between states i and j, worker w has begun a tick.
pub open spec fn began_a_tick(run: Run, w: WorkerId, i: int, j: int) -> bool {
  let (l, l2) = (run[i].workers[w].log, run[j].workers[w].log);
  exists |k: int| l.len() <= k && #[trigger] is_tick_begin_at(l2, k)
}

/// In any stretch of time as long as `max_tick_time`, every worker begins a tick. So no tick, poll or sleep lasts for ever, and there
/// is no long pause between two ticks.
pub open spec fn no_tick_takes_longer(run: Run) -> bool {
  forall |w: WorkerId, i: int, j: int| 0 <= i <= j < run.len() && run[0].has_worker(w)
    && run[j].time >= run[i].time + run[0].limits.max_tick_time ==> #[trigger] began_a_tick(run, w, i, j)
}

// === 2 and 3. The program ===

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

// === 4 and 5. Timers and sockets ===

/// While tid waits for a timer or a socket, the log of a reactor shows this wait.
///
/// NOT COVERED: a task that waits for a socket of another worker than the one that polls it. Its waker is in a list
/// that no log shows (`Waiters` in lion-utility).
pub open spec fn waits_have_events(s: RuntimeState, tid: TaskId) -> bool {
  let l = s.tasks[tid];
  forall |t: int| #[trigger] waits_since(l, t) ==> {
    let (w, r) = s.events[(tid, t)];
    &&& s.events.contains_key((tid, t)) && s.has_worker(w) && 0 <= r < s.workers[w].reactor.len()
    &&& is_event_of(s.workers[w].reactor[r], l[t])
  }
}

/// The reactor looked at the clock, and the time of the timer that was set at r had come.
pub open spec fn saw_its_time(l: ReactorLog, r: int) -> bool {
  get_register_timer_deadline(l[r]) <= max_timestamp_up_to(l, l.len() as int)
}

/// While tid waits for a timer, nobody takes it away, and the reactor sees in time that its time has come. Once the timer has woken
/// tid, nothing is asked any more.
pub open spec fn timers_behave(run: Run, tid: TaskId) -> bool {
  forall |i: int, j: int, t: int| #[trigger] is_idle_from(run, tid, i, j)
    && #[trigger] task_log::waits_for_timer(run[i].tasks[tid], t, run[i].tasks[tid].len() - 1) ==> {
      let (w, r) = run[i].events[(tid, t)];
      let l = run[j].workers[w].reactor;
      ||| timer_waker_called(l, r)
      ||| timer_not_deregistered_through(l, r, l.len() as int)
            && (run[j].time >= run[i].time + run[0].limits.max_timer_time ==> saw_its_time(l, r))
    }
}

/// While tid waits for a socket, its waker for that direction stays, and the reactor hears in time that the socket is ready.
pub open spec fn sockets_behave(run: Run, tid: TaskId) -> bool {
  forall |i: int, j: int, t: int, reading: bool| #[trigger] is_idle_from(run, tid, i, j)
    && #[trigger] task_log::waits_for_socket(run[i].tasks[tid], t, reading, run[i].tasks[tid].len() - 1) ==> {
      let (w, r) = run[i].events[(tid, t)];
      let l = run[j].workers[w].reactor;
      ||| socket_waker_called(l, r)
      ||| waker_stays(l, r, reading)
            && (run[j].time >= run[i].time + run[0].limits.max_io_time ==> got_ready_since(l, r, reading))
    }
}

// === 6 and 7. Wakes ===

/// A reactor called the waker of tid, or tid yielded in its last poll.
pub open spec fn waker_was_called(s: RuntimeState, tid: TaskId) -> bool {
  let l = s.tasks[tid];
  let last = l.len() - 1;
  ||| task_log::has_defer_in_current_poll(l, last)
  ||| exists |t: int| #[trigger] task_log::waits_for_timer(l, t, last)
        && timer_waker_called(s.workers[s.events[(tid, t)].0].reactor, s.events[(tid, t)].1)
  ||| exists |t: int, reading: bool| #[trigger] task_log::waits_for_socket(l, t, reading, last)
        && socket_waker_called(s.workers[s.events[(tid, t)].0].reactor, s.events[(tid, t)].1)
}

/// If the waker of tid was called, tid is idle for less than a tick's time from then on.
pub open spec fn called_wakers_wake(run: Run, tid: TaskId) -> bool {
  forall |i: int, j: int| #[trigger] is_idle_from(run, tid, i, j) && waker_was_called(run[i], tid)
    ==> run[j].time < run[i].time + run[0].limits.max_tick_time
}

/// If tid waits only for another task or thread, somebody wakes it in time.
pub open spec fn somebody_wakes_in_time(run: Run, tid: TaskId) -> bool {
  forall |i: int, j: int| #[trigger] is_idle_from(run, tid, i, j) && waits_only_for_task_wake(run[i].tasks[tid])
    ==> run[j].time < run[i].time + run[0].limits.max_wake_time
}

// === 8 and 9. The logs fit together, and tid has asked for a wake ===

pub open spec fn task_log_fits(s: RuntimeState, tid: TaskId) -> bool {
  is_idle(s, tid) ==> {
    &&& s.tasks.contains_key(tid) && task_log_ends_with_pending(s.tasks[tid])
    &&& waits_have_events(s, tid)
    // PROVEN in lion-utility for each kind of handle: a poll that ends Pending has asked for a wake.
    &&& utilities_inv(s.tasks[tid])
  }
}

/// A task does something only while it is polled.
pub open spec fn idle_tasks_do_nothing(run: Run, tid: TaskId) -> bool {
  forall |i: int, j: int| #[trigger] is_idle_from(run, tid, i, j) ==> run[j].tasks[tid] == run[i].tasks[tid]
}

pub open spec fn environment_ok(run: Run, tid: TaskId) -> bool {
  &&& no_tick_takes_longer(run)
  &&& timers_behave(run, tid) && sockets_behave(run, tid)
  &&& called_wakers_wake(run, tid) && somebody_wakes_in_time(run, tid)
  &&& idle_tasks_do_nothing(run, tid)
  &&& forall |i: int| 0 <= i < run.len() ==> {
    &&& polls_are_limited(#[trigger] run[i], tid) && queues_are_limited(run[i], tid)
    &&& task_log_fits(run[i], tid)
  }
}

}
