use vstd::prelude::*;
use crate::composed::spec::types::TaskId;
use crate::executor::spec::events::is_tick_begin;
use crate::in_time::proof::next_tick::*;
use crate::in_time::{assumptions::*, code::*, state::*, theorem::*};
use crate::stealing::proof::{one_step::*, one_tick::*, queue_wait::*, run_facts::*};
use crate::stealing::spec::{assumptions::*, state::*, steps::*};

// PART 3 OF THE PROOF IN TIME: a task that is somewhere in the runtime is polled soon, however often it is stolen.
//
// The worker that has our task begins its next tick within `max_tick_time`. By then, at least one of these happened:
//   - It waited there since an earlier tick began: one task fewer is ahead of it, or it was taken for its poll, or a thief took it, with no more
//     ahead of it.
//   - A thief carried it: the thief has put it down, and polled the first of what it carries. So one fewer is ahead of it, too. It may also
//     have been stolen again, or taken for its poll.
// So in each two ticks' time, at least one task fewer is ahead of it, on whatever worker.

verus! {

/// What the proof needs of the conditions of the theorem.
pub open spec fn ticks_come(run: TimedRun, limits: TimeLimits) -> bool {
  time_goes_on(run) && keeps_the_rules(states(run)) && ticks_are_limited(run, limits) && sleeps_are_limited(run)
}

/// From when tid has n others ahead of it, until its poll is logged. A thief has just taken it, or its worker just begins a tick.
pub open spec fn time_behind(n: int, limits: TimeLimits, carried: bool) -> int {
  2 * limits.max_tick_time * n + if carried { limits.max_tick_time as int } else { 2 * limits.max_tick_time as int }
}

proof fn one_fewer(n: int, limits: TimeLimits)
  ensures
    time_behind(n, limits, true) == limits.max_tick_time + time_behind(n - 1, limits, false),
    time_behind(n, limits, false) == limits.max_tick_time + time_behind(n, limits, true),
    time_behind(n, limits, false) == 2 * limits.max_tick_time * (n + 1),
{
  let t = 2 * limits.max_tick_time;
  assert(t * n == t * (n - 1) + t) by (nonlinear_arith);
  assert(t * (n + 1) == t * n + t) by (nonlinear_arith);
}

proof fn fewer_is_sooner(m: int, n: int, limits: TimeLimits, carried: bool)
  requires
    m <= n,
  ensures
    time_behind(m, limits, carried) <= time_behind(n, limits, carried),
    0 <= m ==> time_behind(m, limits, carried) >= limits.max_tick_time,
{
  let t = 2 * limits.max_tick_time;
  assert(t * m <= t * n) by (nonlinear_arith) requires m <= n, t >= 0;
  if 0 <= m { assert(t * m >= 0) by (nonlinear_arith) requires m >= 0, t >= 0; }
}

/// What it says: tid waits with n others ahead of it, or a thief carries it with n ahead of it. Then it is polled within `time_behind`.
/// Why: at the next begin of a tick, as said above.
proof fn polled_soon(run: TimedRun, tid: TaskId, limits: TimeLimits, w: WorkerId, i: int, end: int, n: int, carried: bool) -> (k: int)
  requires
    ticks_come(run, limits),
    states(run)[0].has_worker(w),
    0 <= i <= end < run.len(),
    n >= 0,
    carried ==> is_carried(states(run)[i], tid, w, n),
    !carried ==> waits_at(states(run)[i], tid, w, n) && begins_at(states(run), w, i),
    run[end].time >= run[i].time + time_behind(n, limits, carried),
    !is_finished(states(run)[end], tid),
  ensures
    i <= k <= end,
    was_polled_between(states(run), tid, i, k),
    run[k].time <= run[i].time + time_behind(n, limits, carried),
  decreases n, if carried { 0int } else { 1 },
{
  hide(keeps_the_rules);
  hide(ticks_are_limited);
  hide(sleeps_are_limited);
  hide(time_goes_on);
  hide(owns);
  hide(has_in_hand);
  hide(time_behind);
  let s = states(run);
  one_fewer(n, limits);
  fewer_is_sooner(n, n, limits, carried);
  let j = first_begin(run, limits, w, i, end);
  at_a_begin(s, w, j);
  if !carried { at_a_begin(s, w, i); }
  unfinished_before(s, tid, j, end);
  let most = if carried { n - 1 } else { n };
  let r = if carried { while_carried(s, tid, w, i, j, n) } else { a_whole_tick(s, tid, w, i, j, n) };
  if moved_on(s, tid, w, i, j, r, most) {
    let (k, v, m) = r;
    times_grow(run, k, j);
    what_stays(s, 0, k);
    if is_polled_by(s[k], tid, w) {
      taken_is_polled(run, tid, w, i, k, j);
      j
    } else {
      fewer_is_sooner(m, most, limits, true);
      if carried { one_fewer(n - 1, limits); }
      let at = polled_soon(run, tid, limits, v, k, end, m, true);
      polled_since_earlier(s, tid, i, k, at);
      at
    }
  } else {
    let m = r.2;
    assert(waits_at(s[j], tid, w, m) && m < n);
    fewer_is_sooner(m, n - 1, limits, false);
    if !carried { one_fewer(n - 1, limits); }
    let at = polled_soon(run, tid, limits, w, j, end, m, false);
    polled_since_earlier(s, tid, i, j, at);
    at
  }
}

/// What it says: w took tid for its poll at k, and begins its next tick at j. Then the poll is logged by then.
proof fn taken_is_polled(run: TimedRun, tid: TaskId, w: WorkerId, i: int, k: int, j: int)
  requires
    keeps_the_rules(states(run)),
    states(run)[0].has_worker(w),
    0 <= i <= k <= j < run.len(),
    begins_at(states(run), w, j),
    is_polled_by(states(run)[k], tid, w),
    !is_finished(states(run)[j], tid),
  ensures
    was_polled_between(states(run), tid, i, j),
{
  let s = states(run);
  if k == j {
    at_a_begin(s, w, j);
    assert(is_tick_begin(s[j].workers[w].log.last()));
    assert(false);
  }
  it_is_polled(s, tid, w, k, j);
  assert(was_polled_between(s, tid, k, j));
  polled_since_earlier(s, tid, i, k, j);
}

/// What it says: a task that is somewhere at moment i is polled within `time_in_queues`. Why: at the next begin of a tick of the worker that has
/// it, fewer than `max_local_q` are ahead of it, and no stolen tasks can get before it any more. Then `polled_soon`.
pub proof fn is_polled_in_time(run: TimedRun, tid: TaskId, limits: TimeLimits, i: int, end: int) -> (k: int)
  requires
    ticks_come(run, limits),
    program_is_limited(run, tid),
    0 <= i <= end < run.len(),
    is_somewhere(states(run)[i], tid),
    run[end].time >= run[i].time + time_in_queues(run, limits),
    !is_finished(states(run)[end], tid),
  ensures
    i <= k <= end,
    was_polled_between(states(run), tid, i, k),
    run[k].time <= run[i].time + time_in_queues(run, limits),
{
  hide(keeps_the_rules);
  hide(ticks_are_limited);
  hide(sleeps_are_limited);
  hide(time_goes_on);
  hide(owns);
  hide(has_in_hand);
  hide(time_behind);
  let s = states(run);
  let q = run[0].state.limits.max_local_q as int;
  what_stays(s, 0, i);
  let w = choose |w: WorkerId| #[trigger] s[i].has_worker(w) && has_task(s[i].workers[w], tid);
  assert(s[0].has_worker(w));
  one_fewer(q, limits);
  one_fewer(q - 1, limits);
  one_fewer(0, limits);
  fewer_is_sooner(0, q, limits, false);
  let j = first_begin(run, limits, w, i, end);
  at_a_begin(s, w, j);
  unfinished_before(s, tid, j, end);
  if has_in_hand(s[i].workers[w], tid) {
    taken_is_polled(run, tid, w, i, i, j);
    j
  } else if s[i].workers[w].carries.contains(tid) {
    let n = s[i].workers[w].carries.index_of(tid);
    assert(queues_are_limited(s[i], tid));
    fewer_is_sooner(n, q - 1, limits, true);
    polled_soon(run, tid, limits, w, i, end, n, true)
  } else {
    let (k, v, m) = until_the_next_begin(s, tid, w, i, j);
    if waiting(s[j].workers[w]).contains(tid) && owns(s[j].workers[w], tid) {
      what_stays(s, 0, j);
      assert(s[j].has_worker(w) && queues_are_limited(s[j], tid));
      let n = waiting(s[j].workers[w]).index_of(tid);
      assert(waits_at(s[j], tid, w, n) && n < q);
      fewer_is_sooner(n, q - 1, limits, false);
      let at = polled_soon(run, tid, limits, w, j, end, n, false);
      polled_since_earlier(s, tid, i, j, at);
      at
    } else {
      times_grow(run, k, j);
      what_stays(s, 0, k);
      if is_polled_by(s[k], tid, w) {
        taken_is_polled(run, tid, w, i, k, j);
        j
      } else {
        assert(s[k].has_worker(v) && queues_are_limited(s[k], tid));
        assert(s[k].workers[v].carries.contains(tid));
        fewer_is_sooner(m, q - 1, limits, true);
        let at = polled_soon(run, tid, limits, v, k, end, m, true);
        polled_since_earlier(s, tid, i, k, at);
        at
      }
    }
  }
}

}
