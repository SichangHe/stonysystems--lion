use vstd::prelude::*;
use crate::composed::spec::types::TaskId;
use crate::executor::spec::events::*;
use crate::executor::spec::log::*;
use crate::stealing::spec::{assumptions::*, state::*, steps::*};

// PART 2 OF THE PROOF: logs only grow along a run, and each worker begins a tick in time.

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

/// What it says: from state i to j, the number of workers and the limits stay, and time does not go back.
pub proof fn what_stays(run: Run, i: int, j: int)
  requires
    keeps_the_rules(run),
    0 <= i <= j < run.len(),
  ensures
    run[j].workers.len() == run[i].workers.len(),
    run[j].limits == run[i].limits,
    run[i].time <= run[j].time,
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

/// The step to state j is that w begins a tick.
pub open spec fn begins_at(run: Run, w: WorkerId, j: int) -> bool {
  &&& 0 < j < run.len() && log_at(run, w, j).len() == log_at(run, w, j - 1).len() + 1
  &&& is_tick_begin(log_at(run, w, j).last())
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

/// What it says: if w's log got the begin of a tick between i and j, there is a first state at which that happened.
proof fn first_begin(run: Run, w: WorkerId, i: int, j: int) -> (k: int)
  requires
    keeps_the_rules(run),
    run[0].has_worker(w),
    0 <= i <= j < run.len(),
    began_a_tick(run, w, i, j),
  ensures
    i < k <= j,
    begins_at(run, w, k),
    forall |m: int| i < m < k ==> !#[trigger] begins_at(run, w, m),
  decreases j - i,
{
  let (l, l2) = (log_at(run, w, i), log_at(run, w, j));
  let x = choose |x: int| l.len() <= x && #[trigger] is_tick_begin_at(l2, x);
  if i == j {
    assert(false);
    j
  } else if began_a_tick(run, w, i, j - 1) {
    first_begin(run, w, i, j - 1)
  } else {
    one_event_at_most(run, w, j - 1);
    let l1 = log_at(run, w, j - 1);
    if x < l1.len() { assert(is_tick_begin_at(l1, x)); }
    assert(l2 != l1 && x == l1.len());
    assert forall |m: int| i < m < j implies !#[trigger] begins_at(run, w, m) by {
      if begins_at(run, w, m) {
        logs_only_grow(run, w, i, m - 1);
        logs_only_grow(run, w, m, j - 1);
        let y = log_at(run, w, m).len() - 1;
        assert(l1[y] == log_at(run, w, m)[y]);
        assert(is_tick_begin_at(l1, y));
      }
    }
    j
  }
}

/// What it says: w begins a tick within `max_tick_time` after state i, if the run lasts that long. Why: this is what we assume of time. As
/// time does not jump, the state in which it happens is not later than that.
pub proof fn next_begin(run: Run, w: WorkerId, i: int, j: int) -> (k: int)
  requires
    keeps_the_rules(run),
    no_tick_takes_longer(run),
    run[0].has_worker(w),
    0 <= i <= j < run.len(),
    run[j].time >= run[i].time + run[0].limits.max_tick_time,
  ensures
    i < k <= j,
    begins_at(run, w, k),
    run[k].time <= run[i].time + run[0].limits.max_tick_time,
    forall |m: int| i < m < k ==> !#[trigger] begins_at(run, w, m),
  decreases j - i,
{
  assert(began_a_tick(run, w, i, j));
  if i < j && run[j - 1].time >= run[i].time + run[0].limits.max_tick_time {
    next_begin(run, w, i, j - 1)
  } else {
    let k = first_begin(run, w, i, j);
    let step = step_at(run, j - 1);
    what_stays(run, k, j);
    k
  }
}

}
