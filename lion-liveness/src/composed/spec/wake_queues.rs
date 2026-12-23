use vstd::prelude::*;
#[allow(unused_imports)]
use crate::composed::spec::state::*;
#[allow(unused_imports)]
use crate::composed::spec::types::*;
use crate::executor::spec::log as executor_log;
#[allow(unused_imports)]
use crate::executor::spec::events as executor_events;
use crate::reactor::spec::log as reactor_log;

verus! {

// ============================================================================
// Wake-queue DERIVED quantities (wake-routing, Phase A: Deferred)
//
// Each wake queue is modeled as a DERIVED spec function of the logs — pinned to
// the actual wake/drain events, NOT a free ComposedState field or a free env
// assumption. This is the dual of the injection queue's `injection_schedule` +
// `pop_follows_schedule`, but for INTERNAL causes the queue content must be tied
// to the events (here: the task's own `Defer` op and the `Drain{Deferred}`
// events), so it is derived rather than a free schedule.
// ============================================================================

// A Drain{Deferred} event containing tid occurs strictly after `start`.
pub open spec fn deferred_drained_after(l: executor_log::Log, tid: TaskId, start: int) -> bool {
  exists |d: int|
    #![trigger l[d]]
    start < d < l.len() &&
    executor_log::is_drain_deferred_at(l, d) &&
    executor_log::task_id_in_drain_at(l, d, tid)
}

// tid currently sits in the (derived) Deferred queue: its most recent poll ended
// Pending with a `Defer` in that poll, and no `Drain{Deferred}` has taken it
// since. Determined ENTIRELY by the logs (task self-defer + executor drains) —
// no free field, no owner resolution (Deferred is a self-wake).
pub open spec fn in_deferred_queue(s: ComposedState, tid: TaskId) -> bool {
  s.task_logs.contains_key(tid) &&
  executor_log::last_poll_is_pending(s.executor_log, tid) &&
  crate::utilities::spec::log::has_defer_in_current_poll(
    s.task_logs[tid], (s.task_logs[tid].len() - 1) as int) &&
  !deferred_drained_after(
    s.executor_log, tid, executor_log::last_poll_idx_for_id(s.executor_log, tid))
}

// tid is in the runnable FIFO before the step, or some drain of the step puts it there. The
// drain may be of any source: the executor keeps a woken task in ONE queue, that of its first
// wake, so a later wake from another source finds the task queued and adds nothing.
pub open spec fn queued_or_drained_in_step(
  l: executor_log::Log, l_prime: executor_log::Log, tid: TaskId,
) -> bool {
  ||| in_run_queue(l, tid)
  ||| exists |d: int|
        #![trigger l_prime[d]]
        l.len() as int <= d < l_prime.len() &&
        executor_log::is_drain_at(l_prime, d) &&
        executor_log::task_id_in_drain_at(l_prime, d, tid)
}

// STEP constraint (goes in composed_progress): the MODELED routing of a yield. A task that
// yielded (in_deferred_queue) is runnable, or the step drains it. Not always from the
// Deferred queue: a task that is also woken in the poll in which it yields goes to the
// TaskWake queue only.
pub open spec fn deferred_drain_step(s: ComposedState, s_prime: ComposedState) -> bool {
  forall |tid: TaskId|
    #![trigger in_deferred_queue(s, tid)]
    in_deferred_queue(s, tid) ==>
    queued_or_drained_in_step(s.executor_log, s_prime.executor_log, tid)
}

// ============================================================================
// Timer, io and task wakes. Assumed, both on states (env_N): a wake gets the task into the
// runnable FIFO in time. This is about threads and the operating system too: another thread
// that wakes the task may be stopped between its push and its interrupt. Until it goes on, a
// busy executor may leave the task where it is, and every later wake of it, even by its timer,
// adds nothing.
// ============================================================================

pub open spec fn in_run_queue(l: executor_log::Log, tid: TaskId) -> bool {
  crate::executor::invariants::fifo_task_selection::fifo_queue_at(l, l.len() as int).contains(tid)
}

// The WakeTask at w is for a timer or io that tid waits for: tid registered the timer, or set the
// waker of the io, in its current poll, and the reactor fired it after that.
// Resource ids are reused, and the logs of task and reactor are matched by id only. So a wake of
// an earlier timer with the same id and waker counts too.
pub open spec fn own_wake_fired_at(s: ComposedState, tid: TaskId, w: int) -> bool {
  let l = s.reactor_log;
  let last = (s.task_logs[tid].len() - 1) as int;
  let rid = crate::reactor::spec::events::get_wake_task_source_rid(l[w]);
  s.task_logs.contains_key(tid) &&
  reactor_log::is_wake_task_at(l, w) && {
    ||| crate::utilities::spec::log::has_timer_registered_in_current_poll(s.task_logs[tid], rid, last) &&
        (exists |i: int|
          #![trigger l[i]]
          0 <= i < w &&
          reactor_log::is_succ_register_timer_at(l, i) &&
          crate::reactor::spec::events::get_register_timer_rid(l[i]) == rid &&
          crate::reactor::spec::events::get_register_timer_waker(l[i])
            == crate::reactor::spec::events::get_wake_task_waker(l[w]))
    ||| crate::utilities::spec::log::is_io_active(s.task_logs[tid], rid, last) &&
        crate::utilities::spec::log::has_waker_set_in_current_poll(s.task_logs[tid], rid, last) &&
        0 <= crate::reactor::contracts::bounded_io_wakeup::find_last_set_waker_for_rid(
          l, rid, l.len() as int) < w
  }
}

// ASSUMED (env_N). Once a timer or io that tid waits for has fired, and n parks have ended since,
// tid is runnable, unless it was polled in the meantime.
#[verifier::opaque]
pub open spec fn fired_wake_queued_within(s: ComposedState, tid: TaskId, n: nat) -> bool {
  forall |w: int|
    #![trigger own_wake_fired_at(s, tid, w)]
    own_wake_fired_at(s, tid, w) &&
    executor_log::last_poll_is_pending(s.executor_log, tid) &&
    crate::composed::spec::alignment::count_park_cycles_in(
      s.reactor_log, w, s.reactor_log.len() as int) >= n
    ==> in_run_queue(s.executor_log, tid)
}

// In its current poll the task asked for a task wake, and for nothing else that could wake it.
pub open spec fn waits_only_for_task_wake(l: crate::utilities::spec::log::Log) -> bool {
  let last = (l.len() - 1) as int;
  crate::utilities::spec::log::has_pass_waker_in_current_poll(l, last) &&
  !crate::utilities::spec::log::has_active_timer_with_waker(l, last) &&
  !crate::utilities::spec::log::has_active_io_with_waker(l, last) &&
  !crate::utilities::spec::log::has_defer_in_current_poll(l, last)
}

// ASSUMED (env_N). A task that waits only for a task wake is runnable n ticks after its last
// poll. This includes that somebody wakes it: lion-liveness does not model who does. A task
// that also has a timer, io or yield needs no such promise.
#[verifier::opaque]
pub open spec fn task_wake_queued_within(s: ComposedState, tid: TaskId, n: nat) -> bool {
  s.task_logs.contains_key(tid) &&
  executor_log::last_poll_is_pending(s.executor_log, tid) &&
  waits_only_for_task_wake(s.task_logs[tid]) &&
  executor_log::count_tick_ends_after(
    s.executor_log, executor_log::last_poll_idx_for_id(s.executor_log, tid)) >= n
  ==> in_run_queue(s.executor_log, tid)
}

}
