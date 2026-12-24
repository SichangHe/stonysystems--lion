use vstd::prelude::*;
#[allow(unused_imports)]
use crate::composed::spec::state::*;
#[allow(unused_imports)]
use crate::composed::spec::types::*;
use crate::executor::spec::log as executor_log;
use crate::reactor::spec::log as reactor_log;

verus! {

// t4b i-keyed delivery trigger: the task registered a timer in its CURRENT
// poll and the reactor fired THAT registration's OWN waker — response_at at a
// CURRENT-poll-owned reactor index i. Reuse-faithful: a stale registration's old fire
// (a different waker) does NOT satisfy it (i must be current-poll-owned and carry rid's
// current registration). rid is derived from i (get_register_timer_rid(reactor[i])), so
// the ∃ is single-variable in i.
pub open spec fn timer_wake_owned(s: WorkerView, tid: TaskId) -> bool {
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
pub open spec fn reactor_wake_arrival(s: WorkerView, tid: TaskId) -> bool {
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

// In its current poll the task asked for a task wake, and for nothing else that could wake it.
pub open spec fn waits_only_for_task_wake(l: crate::utilities::spec::log::Log) -> bool {
  let last = (l.len() - 1) as int;
  crate::utilities::spec::log::has_pass_waker_in_current_poll(l, last) &&
  !crate::utilities::spec::log::has_active_timer_with_waker(l, last) &&
  !crate::utilities::spec::log::has_active_io_with_waker(l, last) &&
  !crate::utilities::spec::log::has_defer_in_current_poll(l, last)
}

/// The reactor fired for tid, or tid yielded in its last poll. So its waker was called.
pub open spec fn waker_was_called(s: WorkerView, tid: TaskId) -> bool {
  &&& executor_log::last_poll_is_pending(s.executor_log, tid)
  &&& ({
    ||| reactor_wake_arrival(s, tid)
    ||| s.task_logs.contains_key(tid) && crate::utilities::spec::log::has_defer_in_current_poll(
          s.task_logs[tid], (s.task_logs[tid].len() - 1) as int)
  })
}

}
