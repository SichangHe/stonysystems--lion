use vstd::prelude::*;
use crate::composed::spec::types::TaskId;
use crate::in_time::proof::{next_tick::times_grow, queue_wait::*, wake::is_woken_in_time};
use crate::in_time::{assumptions::*, code::*, state::*, theorem::*};
use crate::stealing::proof::{every_task_finishes::one_more_poll, queue_wait::*, run_facts::*, wakes::still_polled};
use crate::stealing::spec::{assumptions::*, state::*, steps::*};

// PART 4 OF THE PROOF IN TIME: poll after poll, until the task is finished.

verus! {

/// The parts of the conditions, while the rest stays hidden.
proof fn what_applies(run: TimedRun, tid: TaskId, limits: TimeLimits)
  requires
    theorem_applies(run, tid, limits),
  ensures
    ticks_come(run, limits),
    program_is_limited(run, tid),
{
}

/// What it says: a task that was polled and has not finished is polled again within `time_between_polls`. Why: it is idle until it is woken
/// (part 2), and then part 3 applies.
proof fn next_poll(run: TimedRun, tid: TaskId, limits: TimeLimits, i: int, end: int) -> (k: int)
  requires
    theorem_applies(run, tid, limits),
    0 <= i <= end < run.len(),
    was_polled(states(run)[i], tid),
    !is_finished(states(run)[end], tid),
    run[end].time >= run[i].time + time_between_polls(run, limits),
  ensures
    i <= k <= end,
    was_polled_between(states(run), tid, i, k),
    run[k].time <= run[i].time + time_between_polls(run, limits),
{
  hide(theorem_applies);
  hide(keeps_the_rules);
  hide(is_somewhere);
  hide(is_finished);
  hide(was_polled);
  hide(time_in_queues);
  let s = states(run);
  what_applies(run, tid, limits);
  let from = if is_somewhere(s[i], tid) {
    i
  } else {
    unfinished_before(s, tid, i, end);
    let k = is_woken_in_time(run, tid, limits, i, end);
    unfinished_before(s, tid, k, end);
    still_polled(s, tid, i, k);
    k
  };
  let k = is_polled_in_time(run, tid, limits, from, end);
  polled_since_earlier(s, tid, i, from, k);
  k
}

/// What it says: after n times `time_between_polls`, a task that has not finished was polled n more times. Why: poll by poll.
proof fn n_more_polls(run: TimedRun, tid: TaskId, limits: TimeLimits, i: int, end: int, n: nat) -> (k: int)
  requires
    theorem_applies(run, tid, limits),
    0 <= i <= end < run.len(),
    was_polled(states(run)[i], tid),
    !is_finished(states(run)[end], tid),
    run[end].time >= run[i].time + n * time_between_polls(run, limits),
  ensures
    i <= k <= end,
    n_polls(states(run)[k], tid) >= n_polls(states(run)[i], tid) + n,
  decreases n,
{
  hide(theorem_applies);
  hide(keeps_the_rules);
  hide(time_between_polls);
  hide(is_finished);
  hide(was_polled);
  hide(n_polls);
  if n == 0 {
    i
  } else {
    let one = time_between_polls(run, limits);
    let rest = (n - 1) as nat;
    assert(n * one == one + rest * one) by (nonlinear_arith) requires n == rest + 1;
    assert(rest * one >= 0) by (nonlinear_arith) requires rest >= 0, one >= 0;
    what_applies(run, tid, limits);
    let k = next_poll(run, tid, limits, i, end);
    one_more_poll(states(run), tid, i, k);
    n_more_polls(run, tid, limits, k, end, rest)
  }
}

/// The theorem for one run and one task. Why: the first poll comes within `time_in_queues`, if it was not before. Then come `max_polls` more, and
/// a task with so many polls is finished.
proof fn this_task_finishes(run: TimedRun, tid: TaskId, limits: TimeLimits, end: int)
  requires
    theorem_applies(run, tid, limits),
    0 <= end < run.len(),
    run[end].time >= run[0].time + time_to_finish(run, limits),
  ensures
    is_finished(run[end].state, tid),
{
  hide(time_between_polls);
  hide(time_in_queues);
  hide(n_polls);
  hide(code_is_right);
  hide(keeps_the_rules);
  let s = states(run);
  what_applies(run, tid, limits);
  if !is_finished(s[end], tid) {
    let n = run[0].state.limits.max_polls;
    assert(n * time_between_polls(run, limits) >= 0) by (nonlinear_arith) requires n >= 0, time_between_polls(run, limits) >= 0;
    let i = if was_polled(s[0], tid) {
      0
    } else {
      let k = is_polled_in_time(run, tid, limits, 0, end);
      one_more_poll(s, tid, 0, k);
      k
    };
    let k = n_more_polls(run, tid, limits, i, end, n);
    what_stays(s, 0, k);
    assert(polls_are_limited(s[k], tid));
    unfinished_before(s, tid, k, end);
  }
}

/// THE THEOREM IS TRUE, for every run in which the conditions hold.
pub proof fn every_task_finishes_is_true()
  ensures
    every_task_finishes(),
{
  assert forall |run: TimedRun, tid: TaskId, limits: TimeLimits, j: int|
    #[trigger] theorem_applies(run, tid, limits) && 0 <= j < run.len()
      && #[trigger] run[j].time >= run[0].time + time_to_finish(run, limits)
    implies is_finished(run[j].state, tid) by {
    this_task_finishes(run, tid, limits, j);
  }
}

}
