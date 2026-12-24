use vstd::prelude::*;
use crate::composed::proof::every_task_finishes::a_new_poll_counts;
use crate::composed::spec::types::TaskId;
use crate::executor::spec::log::*;
use crate::stealing::proof::{queue_wait::*, run_facts::*, wakes::*};
use crate::stealing::spec::{assumptions::*, state::*, steps::*, theorem::*};

// PART 6 OF THE PROOF: poll after poll, until the task is finished.

verus! {

/// What it says: the polls on the first n workers never get fewer, and a new one on one of them counts. Why: worker by worker.
proof fn polls_add_up(run: Run, tid: TaskId, i: int, k: int, w: WorkerId, n: nat)
  requires
    keeps_the_rules(run),
    0 <= i <= k < run.len(),
    n <= run[0].workers.len(),
    run[0].has_worker(w),
    has_poll_task_for_id_after(log_at(run, w, k), tid, log_at(run, w, i).len() as int),
  ensures
    n_polls_on(run[k], tid, n) >= n_polls_on(run[i], tid, n) + if w < n { 1nat } else { 0 },
  decreases n,
{
  if n > 0 {
    polls_add_up(run, tid, i, k, w, (n - 1) as nat);
    let v = n - 1;
    assert(run[0].has_worker(v));
    logs_only_grow(run, v, i, k);
    a_new_poll_counts(log_at(run, v, i), log_at(run, v, k), tid);
  }
}

/// What it says: tid was polled between i and k, so at k the number of its polls is larger.
proof fn one_more_poll(run: Run, tid: TaskId, i: int, k: int)
  requires
    keeps_the_rules(run),
    0 <= i <= k < run.len(),
    was_polled_between(run, tid, i, k),
  ensures
    n_polls(run[k], tid) >= n_polls(run[i], tid) + 1,
    was_polled(run[k], tid),
{
  let w = choose |w: WorkerId| #[trigger] run[0].has_worker(w)
    && has_poll_task_for_id_after(log_at(run, w, k), tid, log_at(run, w, i).len() as int);
  what_stays(run, 0, i);
  what_stays(run, i, k);
  polls_add_up(run, tid, i, k, w, run[0].workers.len());
  let l = log_at(run, w, k);
  let x = choose |x: int| #![trigger l[x]] log_at(run, w, i).len() <= x < l.len() && is_poll_task_for_id_at(l, x, tid);
  assert(l[x] == l[x]);
  assert(run[k].has_worker(w) && has_poll_for_id(run[k].workers[w].log, tid));
}

/// What it says: a task that was polled and has not finished is polled again within `time_between_polls`. Why: it is idle until it is woken
/// (part 5), and then it is polled in time (part 4).
proof fn next_poll(run: Run, tid: TaskId, i: int, end: int) -> (k: int)
  requires
    keeps_the_rules(run),
    environment_ok(run, tid),
    0 <= i <= end < run.len(),
    was_polled(run[i], tid),
    !is_finished(run[end], tid),
    run[end].time >= run[i].time + time_between_polls(run[0].limits),
  ensures
    i <= k <= end,
    was_polled_between(run, tid, i, k),
    run[k].time <= run[i].time + time_between_polls(run[0].limits),
{
  let limits = run[0].limits;
  let (t, q) = (limits.max_tick_time as int, limits.max_local_q as int);
  assert(2 * t + t * (2 * q + 1) == t + 2 * t * (q + 1)) by (nonlinear_arith);
  assert(time_to_wake(limits) + longest_wait(limits) == time_between_polls(limits));
  let from = if is_somewhere(run[i], tid) {
    i
  } else {
    unfinished_before(run, tid, i, end);
    it_is_woken(run, tid, i, end)
  };
  let k = task_is_polled(run, tid, from, end);
  polled_since_earlier(run, tid, i, from, k);
  k
}

/// What it says: after n times `time_between_polls`, a task that has not finished was polled n more times. Why: poll by poll.
proof fn n_more_polls(run: Run, tid: TaskId, i: int, end: int, n: nat)
  requires
    keeps_the_rules(run),
    environment_ok(run, tid),
    0 <= i <= end < run.len(),
    was_polled(run[i], tid),
    !is_finished(run[end], tid),
    run[end].time >= run[i].time + n * time_between_polls(run[0].limits),
  ensures
    n > 0 ==> n_polls(run[end], tid) >= n_polls(run[i], tid) + n,
  decreases n,
{
  if n > 0 {
    let one = time_between_polls(run[0].limits);
    let rest = (n - 1) as nat;
    assert(n * one == one + rest * one) by (nonlinear_arith) requires n == rest + 1;
    assert(rest * one >= 0) by (nonlinear_arith) requires rest >= 0, one >= 0;
    let k = next_poll(run, tid, i, end);
    one_more_poll(run, tid, i, k);
    if rest > 0 {
      n_more_polls(run, tid, k, end, rest);
    } else {
      let w = choose |w: WorkerId| #[trigger] run[0].has_worker(w)
        && has_poll_task_for_id_after(log_at(run, w, k), tid, log_at(run, w, i).len() as int);
      logs_only_grow(run, w, k, end);
      let (l, l2) = (log_at(run, w, k), log_at(run, w, end));
      let x = choose |x: int| #![trigger l[x]] log_at(run, w, i).len() <= x < l.len() && is_poll_task_for_id_at(l, x, tid);
      assert(l2[x] == l[x]);
      assert(is_poll_task_for_id_at(l2, x, tid));
      assert(was_polled_between(run, tid, i, end));
      one_more_poll(run, tid, i, end);
    }
  }
}

/// The theorem for one run and one task. Why: the first poll comes within `time_in_queues`, if it was not before. Then come `max_polls` more, and
/// a task with so many polls is finished.
proof fn this_task_finishes(run: Run, tid: TaskId, end: int)
  requires
    theorem_applies(run, tid),
    0 <= end < run.len(),
    run[end].time >= run[0].time + time_to_finish(run[0].limits),
  ensures
    is_finished(run[end], tid),
{
  if !is_finished(run[end], tid) {
    let limits = run[0].limits;
    let (t, q) = (limits.max_tick_time as int, limits.max_local_q as int);
    assert(t * (2 * q + 1) <= 2 * t * (q + 1)) by (nonlinear_arith) requires t >= 0;
    assert(limits.max_polls * time_between_polls(limits) >= 0) by (nonlinear_arith)
      requires limits.max_polls >= 0, time_between_polls(limits) >= 0;
    let i = if was_polled(run[0], tid) {
      0
    } else {
      let k = task_is_polled(run, tid, 0, end);
      one_more_poll(run, tid, 0, k);
      k
    };
    n_more_polls(run, tid, i, end, limits.max_polls);
    what_stays(run, 0, end);
    assert(polls_are_limited(run[end], tid));
  }
}

/// THE THEOREM. However often it is stolen, a task is finished within `time_to_finish`, for any number of workers and any limits, if all that
/// `theorem_applies` asks for holds.
pub proof fn every_task_finishes_is_true()
  ensures
    every_task_finishes(),
{
  assert forall |run: Run, tid: TaskId, j: int|
    #[trigger] theorem_applies(run, tid) && 0 <= j < run.len()
      && #[trigger] run[j].time >= run[0].time + time_to_finish(run[0].limits)
    implies is_finished(run[j], tid) by {
    this_task_finishes(run, tid, j);
  }
}

}
