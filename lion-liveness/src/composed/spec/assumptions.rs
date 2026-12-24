use vstd::prelude::*;
use crate::composed::spec::state::*;
use crate::composed::spec::types::*;
use crate::reactor::spec::log as reactor_log;
use crate::reactor::spec::events::*;
use crate::executor::spec::log as executor_log;
use crate::reactor::spec::types::ResourceIdView;
#[cfg(verus_keep_ghost)]
use crate::reactor::contracts::bounded_io_wakeup::*;

verus! {

// CLOCK-GRANULARITY IDEALIZATION (disclosed in TCB_and_limitations.md §2): the
// model's clock is strictly monotone — every GetCurrentTime observes a FRESH
// timestamp. The implementation clock (get_current_time_action) is millisecond-
// granularity and only non-strictly clamped (result >= wheel.elapsed), so a run
// with two reads in the same millisecond falls outside this env clause and thus
// outside the theorem domain. Strictness is load-bearing: the timer bound
// derivation counts time reads as progress toward the deadline
// (timeout_existence.rs); weakening to non-decreasing would need a new
// time-advance-per-park assumption shape as the progress source.
// The definition lives in lion-reactor-spec (single source; re-exported here so
// the env core and the reactor-side proofs provably use the same spec fn).
pub use crate::reactor::timestamps_strictly_increasing;

pub open spec fn count_polls_for_tid(l: executor_log::Log, tid: TaskId) -> nat
  decreases l.len()
{
  if l.len() == 0 {
    0
  } else if executor_log::is_poll_task_for_id_at(l, (l.len() - 1) as int, tid) {
    1 + count_polls_for_tid(l.subrange(0, l.len() - 1), tid)
  } else {
    count_polls_for_tid(l.subrange(0, l.len() - 1), tid)
  }
}

pub open spec fn task_polled_to_ready(l: executor_log::Log, tid: TaskId) -> bool {
  exists |i: int|
    #![trigger l[i]]
    0 <= i < l.len() &&
    executor_log::is_poll_ready_for_id_at(l, i, tid)
}

pub open spec fn is_task_pending_at(s: WorkerView, tid: TaskId, i: int) -> bool {
  0 <= i < s.executor_log.len() &&
  executor_log::is_poll_pending_for_id_at(s.executor_log, i, tid)
}

// t4b (reuse-tolerant A4'): a reactor register-timer index is "current-poll-owned"
// if SOME task's CURRENT poll registered a timer matched (action-mediation) by that
// reactor event. Opaque to bound SMT (the ∃ over (tid,t) is revealed only where a
// concrete owner is supplied).
#[verifier::opaque]
pub open spec fn timer_reg_current_poll_owned(s: WorkerView, reg_idx: int) -> bool {
  exists |tid: TaskId, t: int|
    #![trigger s.task_logs[tid][t]]
    s.task_logs.contains_key(tid) &&
    0 <= t < s.task_logs[tid].len() &&
    crate::utilities::spec::events::is_register_timer(s.task_logs[tid][t]) &&
    crate::utilities::spec::log::in_current_poll_cycle(
      s.task_logs[tid], t, (s.task_logs[tid].len() - 1) as int) &&
    crate::composed::spec::alignment::succ_reactor_event_matches_task_operation(
      s.reactor_log[reg_idx], s.task_logs[tid][t])
}

// === Carried over from the proof module of the theorem for one worker ===

/// tid is finished after so many polls.
pub open spec fn finishes_within(s: WorkerView, tid: TaskId, max_polls: nat) -> bool {
  count_polls_for_tid(s.executor_log, tid) >= max_polls ==> task_polled_to_ready(s.executor_log, tid)
}

/// If the reactor asked for events n times since the last waker for rid, and rid was not taken away
/// meanwhile, then an event came that fits.
pub open spec fn io_ready_forward_here(l: reactor_log::Log, rid: ResourceIdView, n: nat) -> bool {
  let sw_idx = find_last_set_waker_for_rid(l, rid, l.len() as int);
  (sw_idx >= 0 &&
   count_poll_events_in_range(l, sw_idx, l.len() as int) >= n &&
   !(exists |j: int|
       sw_idx < j < l.len() &&
       #[trigger] reactor_log::io_syscall_deregistered_at(l, j) &&
       get_io_syscall_deregister_rid(l[j]) == rid))
  ==> has_io_event_ready_matching_interest_after(l, rid, get_set_waker_interest(l[sw_idx]), sw_idx)
}

/// The timer that the reactor registered at reg_idx is one that tid set in its latest poll.
pub open spec fn is_timer_of(s: WorkerView, tid: TaskId, reg_idx: int) -> bool {
  &&& 0 <= reg_idx < s.reactor_log.len()
  &&& reactor_log::is_succ_register_timer_at(s.reactor_log, reg_idx)
  &&& s.task_logs.contains_key(tid)
  &&& exists |t: int|
        #![trigger s.task_logs[tid][t]]
        0 <= t < s.task_logs[tid].len()
          && crate::utilities::spec::events::is_register_timer(s.task_logs[tid][t])
          && crate::utilities::spec::log::in_current_poll_cycle(
            s.task_logs[tid], t, (s.task_logs[tid].len() - 1) as int)
          && crate::composed::spec::alignment::succ_reactor_event_matches_task_operation(
            s.reactor_log[reg_idx], s.task_logs[tid][t])
}

/// tid waits for the socket rid.
pub open spec fn is_awaited_by(s: WorkerView, tid: TaskId, rid: ResourceIdView) -> bool {
  let last = (s.task_logs[tid].len() - 1) as int;
  &&& s.task_logs.contains_key(tid)
  &&& crate::utilities::spec::log::is_io_active(s.task_logs[tid], rid, last)
  &&& crate::utilities::spec::log::has_waker_set_in_current_poll(s.task_logs[tid], rid, last)
  &&& executor_log::last_poll_is_pending(s.executor_log, tid)
}

/// The timers of tid are not too long, and stay as long as tid waits for them.
pub open spec fn timers_behave(s: WorkerView, tid: TaskId) -> bool {
  forall |reg_idx: int| #[trigger] is_timer_of(s, tid, reg_idx) ==> {
    &&& crate::reactor::invariants::wake_on_expired::timer_not_deregistered_through(
      s.reactor_log, reg_idx, s.reactor_log.len() as int)
    &&& crate::reactor::proof::round_extension::compute_bound(
      get_register_timer_deadline(s.reactor_log[reg_idx]),
      reactor_log::max_timestamp_up_to(s.reactor_log, (reg_idx + 1) as int)) <= s.limits.max_timer_rounds
  }
}

/// The sockets that tid waits for stay registered, and get ready in time.
pub open spec fn sockets_behave(s: WorkerView, tid: TaskId) -> bool {
  forall |rid: ResourceIdView| #[trigger] is_awaited_by(s, tid, rid) ==> {
    &&& io_remains_active_assumption(s.reactor_log, rid)
    &&& io_ready_forward_here(s.reactor_log, rid, s.limits.max_io_rounds)
  }
}

/// What is assumed of the clock, of tid itself, and of its timers and sockets. Nothing of those of other tasks: a
/// connection that stays idle for hours does not matter to tid.
pub open spec fn timers_sockets_and_task_behave(s: WorkerView, tid: TaskId) -> bool {
  &&& timestamps_strictly_increasing(s.reactor_log)
  &&& crate::reactor::timestamps_positive(s.reactor_log)
  &&& timers_behave(s, tid)
  &&& sockets_behave(s, tid)
  &&& finishes_within(s, tid, s.limits.max_polls)
}

}
