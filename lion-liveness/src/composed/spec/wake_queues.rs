use vstd::prelude::*;
#[allow(unused_imports)]
use crate::composed::spec::state::*;
#[allow(unused_imports)]
use crate::composed::spec::types::*;
use crate::executor::spec::log as executor_log;
#[allow(unused_imports)]
use crate::executor::spec::events::{How, Joined};
#[allow(unused_imports)]
use crate::executor::spec::global_log::*;
#[cfg(verus_keep_ghost)]
use crate::executor::invariants::looks_at_global_queue::yields_waiting;
use crate::reactor::spec::log as reactor_log;

verus! {

// t4b i-keyed delivery trigger: the task registered a timer in its CURRENT
// poll and the reactor fired THAT registration's OWN waker — response_at at a
// CURRENT-poll-owned reactor index i. Reuse-faithful: a stale registration's old fire
// (a different waker) does NOT satisfy it (i must be current-poll-owned and carry rid's
// current registration). rid is derived from i (get_register_timer_rid(reactor[i])), so
// the ∃ is single-variable in i.
pub open spec fn timer_wake_owned(s: ComposedState, tid: TaskId) -> bool {
  s.task_logs.contains_key(tid) && {
    let last = (s.task_logs[tid].len() - 1) as int;
    exists |i: int|
      #![trigger crate::reactor::contracts::bounded_timer_wakeup::response_at(s.reactor_log, i)]
      0 <= i < s.reactor_log.len() &&
      reactor_log::is_succ_register_timer_at(s.reactor_log, i) &&
      crate::composed::spec::assumptions::timer_reg_current_poll_owned(s, i) &&
      crate::utilities::spec::log::has_timer_registered_in_current_poll(
        s.task_logs[tid],
        crate::reactor::spec::events::get_register_timer_rid(s.reactor_log[i]), last) &&
      crate::reactor::contracts::bounded_timer_wakeup::response_at(s.reactor_log, i)
  }
}

// An event at or after `start` put tid into the local queue.
pub open spec fn joined_since(l: executor_log::Log, tid: TaskId, start: int) -> bool {
  exists |d: int|
    #![trigger l[d]]
    start <= d < l.len() && executor_log::task_joins_at(l, d, tid)
}

// ============================================================================
// Timer and io wakes.
//
// A wake puts its task into the local queue at once, unless the task is marked as queued: the
// reactor calls the waker on the executor's thread, and the `joined` of the park names the task. lion-liveness does not see
// the waker's code, only that a WakeTask fired in the reactor log. So that the woken task is
// in the queue is a rule of the model: fired_wake_queued_step.
// ============================================================================

// io analog of timer_wake_owned (moved here from assumption_satisfiable.rs, io
// increment): tid's io resource rid is active with a waker set in the current poll,
// and the reactor fired a WakeTask for rid AFTER the last SetWaker (re-arm safe —
// find_last_set_waker anchors the CURRENT waiter, so a stale registration's old fire
// does not satisfy it). Pinned to the reactor WakeTask event.
pub open spec fn io_wake_in_current_window(l: reactor_log::Log, rid: crate::reactor::spec::types::ResourceIdView) -> bool {
  let sw = crate::reactor::contracts::bounded_io_wakeup::find_last_set_waker_for_rid(l, rid, l.len() as int);
  sw >= 0 &&
  exists |w: int|
    #![trigger l[w]]
    sw < w < l.len() &&
    reactor_log::is_wake_task_at(l, w) &&
    crate::reactor::spec::events::get_wake_task_source_rid(l[w]) == rid
}

// The reactor-wake ARRIVAL for tid: a WakeTask owned by tid has fired in tid's
// current registration window — timer disjunct (timer_wake_owned: response_at at a
// current-poll-owned reg i) OR io disjunct (an active io-wait whose rid has a WakeTask
// after its last SetWaker). Both are pinned to the reactor WakeTask event.
// Opaque (to bound SMT — io_trace_facts_at
// is at the rlimit ceiling and open spec additions perturb it).
#[verifier::opaque]
pub open spec fn reactor_wake_arrival(s: ComposedState, tid: TaskId) -> bool {
  s.task_logs.contains_key(tid) && {
    let last = (s.task_logs[tid].len() - 1) as int;
    ||| timer_wake_owned(s, tid)
    ||| (exists |rid: crate::reactor::spec::types::ResourceIdView|
          #![trigger crate::utilities::spec::log::has_waker_set_in_current_poll(s.task_logs[tid], rid, last)]
          crate::utilities::spec::log::is_io_active(s.task_logs[tid], rid, last) &&
          crate::utilities::spec::log::has_waker_set_in_current_poll(s.task_logs[tid], rid, last) &&
          io_wake_in_current_window(s.reactor_log, rid))
  }
}

pub open spec fn in_run_queue(l: executor_log::Log, tid: TaskId) -> bool {
  crate::executor::invariants::fifo_task_selection::fifo_queue_at(l, l.len() as int).contains(tid)
}

/// tid is in one of the two queues.
pub open spec fn waits_in_a_queue(s: ComposedState, tid: TaskId) -> bool {
  ||| in_run_queue(s.executor_log, tid)
  // By `yields_are_queued`, an entry for the yield is in the global queue then.
  ||| yields_waiting(s.executor_log, tid) > 0
  ||| global_queue(s.global_log).contains(Joined { id: tid, how: How::Woken })
}

// STEP constraint (goes in composed_progress): ASSUMED routing of timer and io wakes. If a
// timer or io that tid waits for has fired and tid was not polled since, tid is in one of the
// queues, or joins the local one during the step, or is in a queue after it.
// Real runs do so, but for two cases, which are outside of the theorem:
// - Another thread has won the wake of tid, but was held up for more than a tick before it put
//   tid into the global queue. The timer or io then finds tid marked as queued and leaves it.
// - Two tasks wait for one io resource, one to read and one to write: io_wake_in_current_window
//   compares the resource, not the waker, so the wake of one also counts for the other.
#[verifier::opaque]
pub open spec fn fired_wake_queued_step(s: ComposedState, s_prime: ComposedState) -> bool {
  forall |tid: TaskId|
    #![trigger reactor_wake_arrival(s, tid)]
    reactor_wake_arrival(s, tid) &&
    executor_log::last_poll_is_pending(s.executor_log, tid)
    ==> {
      ||| waits_in_a_queue(s, tid)
      ||| joined_since(s_prime.executor_log, tid, s.executor_log.len() as int)
      ||| waits_in_a_queue(s_prime, tid)
    }
}

// ============================================================================
// Task wakes: another task or thread calls the waker. lion-liveness does not model who does,
// so that it happens is ASSUMED (env_N).
// ============================================================================

// In its current poll the task asked for a task wake, and for nothing else that could wake it.
pub open spec fn waits_only_for_task_wake(l: crate::utilities::spec::log::Log) -> bool {
  let last = (l.len() - 1) as int;
  crate::utilities::spec::log::has_pass_waker_in_current_poll(l, last) &&
  !crate::utilities::spec::log::has_active_timer_with_waker(l, last) &&
  !crate::utilities::spec::log::has_active_io_with_waker(l, last) &&
  !crate::utilities::spec::log::has_defer_in_current_poll(l, last)
}

// ASSUMED (env_N). Once n ticks have ended since its last poll, a task that waits only for a
// task wake is in one of the queues: by then somebody woke it, and whoever won the wake has put
// the task into a queue. A run in which nobody wakes the task is outside of env_N, as one with a
// socket that never gets ready is.
#[verifier::opaque]
pub open spec fn task_wake_queued_within(s: ComposedState, tid: TaskId, n: nat) -> bool {
  s.task_logs.contains_key(tid) &&
  executor_log::last_poll_is_pending(s.executor_log, tid) &&
  waits_only_for_task_wake(s.task_logs[tid]) &&
  executor_log::count_tick_ends_after(
    s.executor_log, executor_log::last_poll_idx_for_id(s.executor_log, tid)) >= n
  ==> waits_in_a_queue(s, tid)
}

}
