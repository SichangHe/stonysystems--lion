use vstd::prelude::*;
use crate::in_time::{assumptions::*, code::*, state::*};
use crate::stealing::proof::run_facts::*;
use crate::stealing::spec::{state::*, steps::*};

// PART 1 OF THE PROOF IN TIME: every worker begins its next tick soon.

verus! {

/// What it says: worker w begins a tick within `max_tick_time` after moment i, if the run lasts that long.
pub proof fn next_begin(run: TimedRun, limits: TimeLimits, w: WorkerId, i: int, end: int) -> (m: int)
  requires
    time_goes_on(run),
    keeps_the_rules(states(run)),
    ticks_are_limited(run, limits),
    sleeps_are_limited(run),
    states(run)[0].has_worker(w),
    0 <= i <= end < run.len(),
    run[end].time >= run[i].time + limits.max_tick_time,
  ensures
    i < m <= end,
    begins_at(states(run), w, m),
    run[m].time <= run[i].time + limits.max_tick_time,
{
  hide(sleeps_are_limited);
  hide(keeps_the_rules);
  let s = states(run);
  let j = first_at(run, i, end, run[i].time + limits.max_tick_time);
  assert(run[0].state.has_worker(w));
  assert(began_a_tick(run, w, i, j));
  let k = choose |k: int| run[i].state.workers[w].log.len() <= k
    && #[trigger] crate::executor::spec::log::is_tick_begin_at(run[j].state.workers[w].log, k);
  assert(s[i] == run[i].state && s[j] == run[j].state);
  let m = the_step_of(s, w, i, j, k);
  times_grow(run, m, j);
  m
}

/// What it says: the same, and it is the first tick that w begins after moment i. Why: there is one, so there is a first one.
pub proof fn first_begin(run: TimedRun, limits: TimeLimits, w: WorkerId, i: int, end: int) -> (m: int)
  requires
    time_goes_on(run),
    keeps_the_rules(states(run)),
    ticks_are_limited(run, limits),
    sleeps_are_limited(run),
    states(run)[0].has_worker(w),
    0 <= i <= end < run.len(),
    run[end].time >= run[i].time + limits.max_tick_time,
  ensures
    i < m <= end,
    begins_at(states(run), w, m),
    forall |k: int| i < k < m ==> !#[trigger] begins_at(states(run), w, k),
    run[m].time <= run[i].time + limits.max_tick_time,
{
  let last = next_begin(run, limits, w, i, end);
  let m = the_first(states(run), w, i, i, last);
  times_grow(run, m, last);
  m
}

/// w begins a tick at `last`, and none after i until j.
proof fn the_first(s: Run, w: WorkerId, i: int, j: int, last: int) -> (m: int)
  requires
    0 <= i <= j < last,
    begins_at(s, w, last),
    forall |k: int| i < k <= j ==> !#[trigger] begins_at(s, w, k),
  ensures
    j < m <= last,
    begins_at(s, w, m),
    forall |k: int| i < k < m ==> !#[trigger] begins_at(s, w, k),
  decreases last - j,
{
  if begins_at(s, w, j + 1) { j + 1 } else { the_first(s, w, i, j + 1, last) }
}

/// The first moment from i on at which the time is t.
pub proof fn first_at(run: TimedRun, i: int, end: int, t: nat) -> (j: int)
  requires
    time_goes_on(run),
    0 <= i <= end < run.len(),
    run[i].time <= t <= run[end].time,
  ensures
    i <= j <= end,
    run[j].time == t,
  decreases end - i,
{
  if run[i].time == t { i } else {
    assert(run[i].time <= run[i + 1].time <= run[i].time + 1);
    first_at(run, i + 1, end, t)
  }
}

/// Time never goes back.
pub proof fn times_grow(run: TimedRun, i: int, j: int)
  requires
    time_goes_on(run),
    0 <= i <= j < run.len(),
  ensures
    run[i].time <= run[j].time,
  decreases j - i,
{
  if i < j {
    times_grow(run, i, j - 1);
    assert(run[j - 1].time <= run[j - 1 + 1].time);
  }
}

/// The step that wrote event k, the beginning of a tick, into the log of w.
proof fn the_step_of(s: Run, w: WorkerId, i: int, j: int, k: int) -> (m: int)
  requires
    keeps_the_rules(s),
    s[0].has_worker(w),
    0 <= i <= j < s.len(),
    s[i].workers[w].log.len() <= k < s[j].workers[w].log.len(),
    crate::executor::spec::events::is_tick_begin(s[j].workers[w].log[k]),
  ensures
    i < m <= j,
    begins_at(s, w, m),
  decreases j - i,
{
  one_event_at_most(s, w, j - 1);
  let (l, l2) = (s[j - 1].workers[w].log, s[j].workers[w].log);
  assert(log_at(s, w, j) == l2 && log_at(s, w, j - 1) == l);
  if k == l.len() {
    j
  } else {
    assert(l2[k] == l[k]);
    the_step_of(s, w, i, j - 1, k)
  }
}

}
