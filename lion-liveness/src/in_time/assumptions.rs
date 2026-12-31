use vstd::prelude::*;
use crate::composed::spec::types::TaskId;
use crate::in_time::state::*;
use crate::stealing::spec::state::*;
#[cfg(verus_keep_ghost)]
use crate::stealing::spec::{assumptions::{polls_are_limited, queues_are_limited}, steps::is_between_ticks};
#[cfg(verus_keep_ghost)]
use crate::in_time::code::sleeps_are_limited;
use crate::executor::spec::log::is_tick_begin_at;
use crate::utilities::spec::log as task_log;

// ALL THAT IS ASSUMED of the system and of the program: four things. What must hold of Lion's own code is in `code.rs`.

verus! {

/// ASSUMED 1, of the system and the program: no tick lasts for ever. In any stretch of time as long as `max_tick_time`, each worker begins a tick,
/// whoever owns tid. So the system runs each thread, and each poll of any task ends. Assumed only if Lion asks for no longer sleep than its own limit.
pub open spec fn ticks_are_limited(run: TimedRun, limits: TimeLimits) -> bool {
  sleeps_are_limited(run) ==> forall |w: WorkerId, i: int, j: int| 0 <= i <= j < run.len() && #[trigger] run[0].state.has_worker(w)
    && #[trigger] run[j].time >= #[trigger] run[i].time + limits.max_tick_time ==> began_a_tick(run, w, i, j)
}

/// Between moments i and j, worker w has begun a tick.
pub open spec fn began_a_tick(run: TimedRun, w: WorkerId, i: int, j: int) -> bool {
  let (l, l2) = (run[i].state.workers[w].log, run[j].state.workers[w].log);
  exists |k: int| l.len() <= k && #[trigger] is_tick_begin_at(l2, k)
}

/// ASSUMED 2, of the system, the peers and the program: at least one thing that tid waits for comes in time. One is enough, on whatever
/// worker. The others may stay quiet for ever. A wait that was dropped, as by `select!`, is no longer something that tid waits for.
///
/// Either somebody calls the waker of tid: another task or thread, for example through a channel. That the call wakes tid is not assumed. Or there is a
/// timer or socket of which the system tells whoever asks after that time. That Lion asks, and that this wakes tid, is not assumed here.
/// Nothing is assumed after a poll in which the task yielded, or in which its waker was called: then Lion must wake it.
pub open spec fn one_source_comes_in_time(run: TimedRun, tid: TaskId, limits: TimeLimits) -> bool {
  forall |i: int| 0 <= i < run.len() && #[trigger] is_idle(states(run)[i], tid) && !yielded(run[i], tid)
    && !was_called_in_last_poll(run, tid, i) ==> {
    ||| is_called_after(run, tid, i, limits.max_wait_time)
    ||| exists |t: int| #[trigger] comes_in_time(run, tid, i, t, limits.max_wait_time)
  }
}

/// If tid is still idle after that time, its waker was called meanwhile.
pub open spec fn is_called_after(run: TimedRun, tid: TaskId, i: int, time: nat) -> bool {
  forall |j: int| #[trigger] is_idle_from(states(run), tid, i, j) && run[j].time >= run[i].time + time
    ==> run[j].calls.skip(run[i].calls.len() as int).contains(tid)
}

/// If its reactor asks the system after that time, then by the end of that tick it has heard that source t has come.
pub open spec fn comes_in_time(run: TimedRun, tid: TaskId, i: int, t: int, time: nat) -> bool {
  let w = watcher(run[i], tid, t);
  &&& waits_for_timer(run[i], tid, t) || waits_for_socket(run[i], tid, t, true) || waits_for_socket(run[i], tid, t, false)
  &&& forall |k: int, j: int| i <= k <= j && #[trigger] is_idle_from(states(run), tid, i, j) && run[k].time >= run[i].time + time
        && #[trigger] asked_the_system(run, w, k, j) && is_between_ticks(run[j].state.workers[w])
        ==> source_came(run[j], tid, t)
}

pub open spec fn yielded(m: Moment, tid: TaskId) -> bool {
  task_log::has_defer_in_current_poll(m.state.tasks[tid], m.state.tasks[tid].len() - 1)
}

/// ASSUMED 3 and 4, of the program: tid is finished after `max_polls` polls. At most `max_local_q` tasks wait in the queue in which tid waits.
pub open spec fn program_is_limited(run: TimedRun, tid: TaskId) -> bool {
  forall |i: int| 0 <= i < run.len() ==>
    polls_are_limited(#[trigger] states(run)[i], tid) && queues_are_limited(states(run)[i], tid)
}

pub open spec fn system_and_program_behave(run: TimedRun, tid: TaskId, limits: TimeLimits) -> bool {
  &&& ticks_are_limited(run, limits)
  &&& one_source_comes_in_time(run, tid, limits)
  &&& program_is_limited(run, tid)
}

}
