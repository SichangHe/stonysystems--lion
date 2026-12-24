use vstd::prelude::*;
use crate::composed::spec::types::TaskId;
use crate::executor::spec::events::*;
use crate::executor::spec::log::*;
use crate::stealing::proof::one_step::{still_one_owner, who_owns_it};
use crate::stealing::spec::{state::*, steps::*};

// PART 2 OF THE PROOF: logs only grow along a run, tid has one owner, and how its ticks are counted.

verus! {

pub open spec fn log_at(run: Run, w: WorkerId, i: int) -> Log {
  run[i].workers[w].log
}

pub proof fn step_at(run: Run, i: int) -> (step: Step)
  requires
    keeps_the_rules(run),
    0 <= i < run.len() - 1,
  ensures
    does(run[i], run[i + 1], step),
    only_grows(run[i], run[i + 1]),
{
  assert(one_step(run[i], run[i + 1]));
  choose |step: Step| #[trigger] does(run[i], run[i + 1], step)
}

/// What it says: from state i to j, the number of workers and the limits stay.
pub proof fn what_stays(run: Run, i: int, j: int)
  requires
    keeps_the_rules(run),
    0 <= i <= j < run.len(),
  ensures
    run[j].workers.len() == run[i].workers.len(),
    run[j].limits == run[i].limits,
  decreases j - i,
{
  if i < j {
    what_stays(run, i, j - 1);
    let step = step_at(run, j - 1);
  }
}

/// What it says: worker w obeys its rules in state i.
pub proof fn rules_at(run: Run, w: WorkerId, i: int)
  requires
    keeps_the_rules(run),
    0 <= i < run.len(),
    run[0].has_worker(w),
  ensures
    run[i].has_worker(w),
    worker_ok(run[i].workers[w], run[0].limits.per_tick),
{
  what_stays(run, 0, i);
  assert(run[i].has_worker(w));
}

/// What it says: a step adds at most one event to the log of w.
pub proof fn one_event_at_most(run: Run, w: WorkerId, i: int)
  requires
    keeps_the_rules(run),
    0 <= i < run.len() - 1,
    run[0].has_worker(w),
  ensures
    log_at(run, w, i + 1) == log_at(run, w, i)
      || log_at(run, w, i + 1) == log_at(run, w, i).push(log_at(run, w, i + 1).last()),
{
  rules_at(run, w, i);
  let step = step_at(run, i);
}

pub proof fn logs_only_grow(run: Run, w: WorkerId, i: int, j: int)
  requires
    keeps_the_rules(run),
    0 <= i <= j < run.len(),
    run[0].has_worker(w),
  ensures
    log_at(run, w, i).is_prefix_of(log_at(run, w, j)),
  decreases j - i,
{
  if i < j {
    logs_only_grow(run, w, i, j - 1);
    one_event_at_most(run, w, j - 1);
  }
}

pub proof fn unfinished_before(run: Run, tid: TaskId, i: int, j: int)
  requires
    keeps_the_rules(run),
    0 <= i <= j < run.len(),
    !is_finished(run[j], tid),
  ensures
    !is_finished(run[i], tid),
{
  if is_finished(run[i], tid) {
    let (w, k) = choose |w: WorkerId, k: int| run[i].has_worker(w) && #[trigger] is_poll_ready_for_id_at(run[i].workers[w].log, k, tid);
    what_stays(run, 0, i);
    logs_only_grow(run, w, i, j);
    what_stays(run, i, j);
    assert(log_at(run, w, j)[k] == log_at(run, w, i)[k]);
    assert(run[j].has_worker(w) && is_poll_ready_for_id_at(run[j].workers[w].log, k, tid));
  }
}

/// What it says: w neither polls nor carries anything when it begins a tick, and its last event before was the end of a tick.
pub proof fn at_a_begin(run: Run, w: WorkerId, j: int)
  requires
    keeps_the_rules(run),
    run[0].has_worker(w),
    begins_at(run, w, j),
  ensures
    is_free(run[j - 1].workers[w]) && is_between_ticks(run[j - 1].workers[w]),
    is_free(run[j].workers[w]) && !may_steal(run[j].workers[w].log),
    log_at(run, w, j) == log_at(run, w, j - 1).push(log_at(run, w, j).last()),
{
  rules_at(run, w, j - 1);
  let step = step_at(run, j - 1);
  one_event_at_most(run, w, j - 1);
  let (a, b) = (run[j - 1].workers[w], run[j].workers[w]);
  if step is Copies { assert(is_news(b.log.last()) || is_found_empty(b.log.last())); }
  assert(step is Logs && step->Logs_w == w);
  if may_steal(b.log) {
    let p = choose |p: int| #[trigger] is_found_empty_at(b.log, p)
      && forall |k: int| p < k < b.log.len() ==> !is_tick_begin(#[trigger] b.log[k]) && !is_theft(b.log[k]);
    assert(p < b.log.len() - 1);
    assert(!is_tick_begin(b.log[b.log.len() - 1]));
  }
}

/// What it says: tid has one owner all along. Why: step by step.
pub proof fn one_owner(run: Run, tid: TaskId, i: int)
  requires
    keeps_the_rules(run),
    has_one_owner(run[0], tid),
    0 <= i < run.len(),
  ensures
    has_one_owner(run[i], tid),
  decreases i,
{
  if i > 0 {
    one_owner(run, tid, i - 1);
    let step = step_at(run, i - 1);
    still_one_owner(run[i - 1], run[i], step, tid);
  }
}

pub proof fn ticks_only_grow(run: Run, tid: TaskId, i: int, j: int)
  requires
    0 <= i <= j,
  ensures
    ticks_of_task(run, tid, i) <= ticks_of_task(run, tid, j),
  decreases j - i,
{
  if i < j { ticks_only_grow(run, tid, i, j - 1); }
}

/// What it says: w owns tid at state j. Then a tick counts in this step exactly if w began it. Why: nobody else owns tid.
pub proof fn only_its_ticks_count(run: Run, tid: TaskId, w: WorkerId, j: int)
  requires
    keeps_the_rules(run),
    has_one_owner(run[0], tid),
    0 < j < run.len(),
    run[0].has_worker(w),
    owns(run[j].workers[w], tid),
  ensures
    ticks_of_task(run, tid, j) == ticks_of_task(run, tid, j - 1) + if begins_at(run, w, j) { 1nat } else { 0 },
{
  one_owner(run, tid, j);
  what_stays(run, 0, j);
  assert(run[j].has_worker(w));
}

/// What it says: w has tid at state i. Before a second tick of the owner is counted, w begins a tick, or no longer has tid. Why: until then
/// w is the owner, so only its ticks count.
pub proof fn next_turn(run: Run, tid: TaskId, w: WorkerId, i: int, end: int) -> (j: int)
  requires
    keeps_the_rules(run),
    has_one_owner(run[0], tid),
    run[0].has_worker(w),
    0 <= i <= end < run.len(),
    has_task(run[i].workers[w], tid),
    ticks_of_task(run, tid, end) >= ticks_of_task(run, tid, i) + 1,
  ensures
    i < j <= end,
    begins_at(run, w, j) || !has_task(run[j].workers[w], tid),
    ticks_of_task(run, tid, j) <= ticks_of_task(run, tid, i) + 1,
    forall |k: int| i < k < j ==> !#[trigger] begins_at(run, w, k),
    has_task(run[j - 1].workers[w], tid),
    ticks_of_task(run, tid, j - 1) == ticks_of_task(run, tid, i),
    !begins_at(run, w, j) ==> ticks_of_task(run, tid, j) == ticks_of_task(run, tid, i),
{
  next_turn_from(run, tid, w, i, i, end)
}

/// What it says: w owns tid at m, and does not begin a tick. Then this step counts no tick. Why: if the owner changes, the step is a steal.
proof fn a_change_of_owner_is_no_begin(run: Run, tid: TaskId, w: WorkerId, m: int)
  requires
    keeps_the_rules(run),
    has_one_owner(run[0], tid),
    run[0].has_worker(w),
    0 <= m < run.len() - 1,
    owns(run[m].workers[w], tid),
    !begins_at(run, w, m + 1),
  ensures
    ticks_of_task(run, tid, m + 1) == ticks_of_task(run, tid, m),
{
  what_stays(run, 0, m);
  let step = step_at(run, m);
  assert(run[m].has_worker(w));
  who_owns_it(run[m], run[m + 1], step, tid, w);
  if owns(run[m + 1].workers[w], tid) {
    only_its_ticks_count(run, tid, w, m + 1);
  } else {
    assert(step is Steals);
    assert forall |v: WorkerId| #[trigger] run[m + 1].has_worker(v) implies !begins_at(run, v, m + 1) by {
      assert(run[m].has_worker(v));
      assert(run[m + 1].workers[v].log == run[m].workers[v].log);
    }
  }
}

/// The same, once nothing happened until state m.
proof fn next_turn_from(run: Run, tid: TaskId, w: WorkerId, i: int, m: int, end: int) -> (j: int)
  requires
    keeps_the_rules(run),
    has_one_owner(run[0], tid),
    run[0].has_worker(w),
    0 <= i <= m <= end < run.len(),
    has_task(run[m].workers[w], tid),
    ticks_of_task(run, tid, m) == ticks_of_task(run, tid, i),
    forall |k: int| i < k <= m ==> !#[trigger] begins_at(run, w, k),
    ticks_of_task(run, tid, end) >= ticks_of_task(run, tid, i) + 1,
  ensures
    i < j <= end,
    begins_at(run, w, j) || !has_task(run[j].workers[w], tid),
    ticks_of_task(run, tid, j) <= ticks_of_task(run, tid, i) + 1,
    forall |k: int| i < k < j ==> !#[trigger] begins_at(run, w, k),
    has_task(run[j - 1].workers[w], tid),
    ticks_of_task(run, tid, j - 1) == ticks_of_task(run, tid, i),
    !begins_at(run, w, j) ==> ticks_of_task(run, tid, j) == ticks_of_task(run, tid, i),
  decreases end - m,
{
  hide(keeps_the_rules);
  hide(has_one_owner);
  if begins_at(run, w, m + 1) || !has_task(run[m + 1].workers[w], tid) {
    if !begins_at(run, w, m + 1) { a_change_of_owner_is_no_begin(run, tid, w, m); }
    m + 1
  } else {
    only_its_ticks_count(run, tid, w, m + 1);
    next_turn_from(run, tid, w, i, m + 1, end)
  }
}

}
