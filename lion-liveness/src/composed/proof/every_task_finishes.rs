use vstd::prelude::*;
use crate::composed::proof::{back_in_the_queue::*, example_run::*, many_ticks::*, next_poll::*, queue_place::*};
use crate::composed::spec::assumptions::*;
use crate::composed::spec::runtime::*;
use crate::composed::spec::theorem::*;
use crate::composed::spec::types::TaskId;
use crate::executor::invariants::{executor_inv, valid_task_polling::*};
use crate::executor::proof::local_wait::last_poll_idx_properties;
use crate::executor::spec::events::*;
use crate::executor::spec::log::{Log as ExecutorLog, *};
use crate::executor::spec::types::PollResult;

// PART 4 OF THE PROOF: poll after poll, until the task is finished.
//
// The first poll comes in time, and so does each next one (part 3). The statement assumes that the task needs at most
// `max_polls` polls. So after that many waits it is finished.
//
// Lines like `assert(l[i] == l[i])` say nothing new. They only point the solver to entry i of the log.

verus! {

/// What it says: a task that was polled is finished, or its last poll ended pending. Why: a poll has three results. The third,
/// Invalid, is only for a task that had finished before.
proof fn polled_task_is_finished_or_pending(l: ExecutorLog, tid: TaskId, per_tick: nat)
  requires
    executor_inv(l, per_tick),
    has_poll_for_id(l, tid),
  ensures
    task_polled_to_ready(l, tid) || last_poll_is_pending(l, tid),
{
  last_poll_idx_properties(l, tid);
  let i = last_poll_idx_for_id(l, tid);
  let rule = valid_task_polling();
  assert((rule.acceptance)(l, i));
  assert((rule.validity)(l, i));
  match get_poll_result(l[i]) {
    PollResult::Pending => {},
    PollResult::Ready(nothing) => { assert(nothing == ()); assert(is_poll_ready_for_id_at(l, i, tid) && l[i] == l[i]); },
    PollResult::Invalid => {
      let j = choose |j: int| #![trigger l[j]] 0 <= j < i && is_poll_task_at(l, j) && get_poll_task_id(l[j]) == tid
        && get_poll_result(l[j]) == PollResult::<()>::Ready(());
      assert(is_poll_ready_for_id_at(l, j, tid) && l[j] == l[j]);
    },
  }
}

/// What it says: the number of polls never gets smaller, and a new poll makes it larger. Why: the log only grows.
proof fn a_new_poll_counts(l: ExecutorLog, l2: ExecutorLog, tid: TaskId)
  requires
    l.is_prefix_of(l2),
  ensures
    count_polls_for_tid(l2, tid) >= count_polls_for_tid(l, tid),
    has_poll_task_for_id_after(l2, tid, l.len() as int) ==> count_polls_for_tid(l2, tid) >= count_polls_for_tid(l, tid) + 1,
  decreases l2.len(),
{
  if l.len() == l2.len() {
    assert(l =~= l2);
  } else {
    let before = l2.subrange(0, l2.len() - 1);
    let last = l2.len() - 1;
    a_new_poll_counts(l, before, tid);
    if has_poll_task_for_id_after(l2, tid, l.len() as int) && !is_poll_task_for_id_at(l2, last, tid) {
      let i = choose |i: int| #![trigger l2[i]] l.len() <= i < l2.len() && is_poll_task_for_id_at(l2, i, tid);
      assert(before[i] == l2[i]);
    }
  }
}

proof fn finished_stays_finished(l: ExecutorLog, l2: ExecutorLog, tid: TaskId)
  requires
    l.is_prefix_of(l2),
    task_polled_to_ready(l, tid),
  ensures
    task_polled_to_ready(l2, tid),
{
  let i = choose |i: int| #![trigger l[i]] 0 <= i < l.len() && is_poll_ready_for_id_at(l, i, tid);
  assert(l2[i] == l[i]);
}

/// What it says: a task was polled. After n times `ticks_between_polls` it is finished, or was polled n more times.
/// Why: induction over n. An unfinished task's last poll ended pending, so the next one comes in time (part 3).
proof fn finished_or_n_more_polls(s: RuntimeState, s2: RuntimeState, w: WorkerId, tid: TaskId, n: nat)
  requires
    state_ok(s, w, tid),
    has_poll_for_id(s.workers[w].worker, tid),
    ticks(s, s2, w, tid, n * ticks_between_polls(s.limits)),
  ensures
    task_polled_to_ready(s2.workers[w].worker, tid)
      || count_polls_for_tid(s2.workers[w].worker, tid) >= count_polls_for_tid(s.workers[w].worker, tid) + n,
  decreases n,
{
  let one = ticks_between_polls(s.limits);
  ticks_keep_all(s, s2, w, tid, n * one);
  polled_task_is_finished_or_pending(s.workers[w].worker, tid, s.limits.per_tick);
  if task_polled_to_ready(s.workers[w].worker, tid) {
    finished_stays_finished(s.workers[w].worker, s2.workers[w].worker, tid);
  } else if n == 0 {
    a_new_poll_counts(s.workers[w].worker, s2.workers[w].worker, tid);
  } else {
    let rest = (n - 1) as nat;
    assert(n * one == one + rest * one) by (nonlinear_arith) requires n == rest + 1;
    let mid = cut_ticks(s, s2, w, tid, one, rest * one);
    let (l, m) = (s.workers[w].worker, mid.workers[w].worker);
    ticks_keep_all(s, mid, w, tid, one);
    next_poll_comes_in_time(s, mid, w, tid);
    a_new_poll_counts(l, m, tid);
    let i = choose |i: int| #![trigger m[i]] l.len() <= i < m.len() && is_poll_task_for_id_at(m, i, tid);
    assert(has_poll_for_id(m, tid)) by { assert(m[i] == m[i]); }
    finished_or_n_more_polls(mid, s2, w, tid, rest);
  }
}

/// The theorem for one task and one run. Why: the first poll comes in time, if it was not before. Then come `max_polls` more, and a
/// task with so many polls is finished.
proof fn this_task_finishes(s: RuntimeState, s2: RuntimeState, w: WorkerId, tid: TaskId, k: nat)
  requires
    theorem_applies(s, w, tid, k),
    runs(s, s2, w, tid, ticks_to_finish(s.limits, k)),
  ensures
    task_polled_to_ready(s2.workers[w].worker, tid),
{
  let first = ticks_to_first_poll(s.limits, k);
  let rest = s.limits.max_polls * ticks_between_polls(s.limits);
  a_run_is_ticks(s, s2, w, tid, first + rest);
  let polled = cut_ticks(s, s2, w, tid, first, rest);
  ticks_keep_all(s, polled, w, tid, first);
  let (l, m) = (s.workers[w].worker, polled.workers[w].worker);
  let i = if was_polled_before(s, w, tid) {
    let i = choose |i: int| #![trigger l[i]] 0 <= i < l.len() && is_poll_task_for_id_at(l, i, tid);
    assert(m[i] == l[i]);
    i
  } else {
    first_poll_comes_in_time(s, polled, w, tid, k);
    choose |i: int| #![trigger m[i]] l.len() <= i < m.len() && is_poll_task_for_id_at(m, i, tid)
  };
  assert(has_poll_for_id(m, tid)) by { assert(m[i] == m[i]); }
  finished_or_n_more_polls(polled, s2, w, tid, s.limits.max_polls);
  ticks_keep_all(polled, s2, w, tid, rest);
}

/// THE THEOREM. Once a task is in the queue of its worker, or was polled before, it is finished after `ticks_to_finish` ticks of that worker, for any
/// number of workers and any limits, if all that `theorem_applies` and `runs` ask for holds.
pub proof fn every_task_finishes_is_true()
  ensures
    every_task_finishes(),
{
  assert forall |s: RuntimeState, s2: RuntimeState, w: WorkerId, tid: TaskId, k: nat|
    #[trigger] theorem_applies(s, w, tid, k) && #[trigger] runs(s, s2, w, tid, ticks_to_finish(s.limits, k))
    implies task_polled_to_ready(s2.workers[w].worker, tid) by {
    this_task_finishes(s, s2, w, tid, k);
  }
}

// === Which tasks the theorem covers, and from when ===

/// What it says: a new task that has joined the queue of w and has not finished has one of the two starts of the theorem, at each
/// moment between two ticks of w. So the theorem covers it from the end of the tick on in which it joined.
/// Why: its entry stays in the queue until its poll. So it is still there, or it was polled.
pub proof fn a_spawned_task_has_a_start(s: RuntimeState, w: WorkerId, tid: TaskId) -> (k: nat)
  requires
    runtime_ok(s, w),
    owns(s, w, tid),
    stays_with_its_worker(s, w, tid),
    unseen_steals_took_the_first(s.workers[w]),
    !tid_returned_ready_before(s.workers[w].worker, s.workers[w].worker.len() as int, tid),
  ensures
    has_arrived(s, w, tid, k) || was_polled_before(s, w, tid),
{
  let l = s.workers[w];
  let j = l.queue.index_of(QueueEvent::Joined(Joined { id: tid, how: How::Spawned }));
  assert(copied(l.worker.take(0)) =~= seq![]);
  joined_task_waits_or_was_polled(l, s.limits.per_tick, tid, 0, j);
  if waiting(l).contains(tid) { waiting(l).index_of(tid) as nat } else { 0 }
}

/// What it says: the case that the first start alone would leave out. In the first example run, the task is polled in tick 1 and woken and
/// polled in tick 3. After ticks 1 and 2 it is not in the queue, but the second start holds.
proof fn the_second_start_is_needed(tid: TaskId, limits: Limits, n: nat, k: nat)
  requires
    1 <= n < 3,
    enough_for_the_run(limits),
  ensures
    !has_arrived(state_after(tid, limits, n), 1, tid, k),
    theorem_applies(state_after(tid, limits, n), 1, tid, k),
{
  let s = state_after(tid, limits, n);
  assert(s.workers[1] == logs_after(tid, n));
  queue_facts(tid, n);
  worker_1_owns_it(tid, limits, n);
  last_poll_facts(tid, n);
  state_is_ok(tid, limits, n);
  logs_fit(tid, limits, n);
}

}
