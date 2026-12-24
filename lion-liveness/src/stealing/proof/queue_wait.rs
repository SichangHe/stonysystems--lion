use vstd::prelude::*;
use crate::composed::spec::types::TaskId;
use crate::executor::spec::log::*;
use crate::stealing::proof::{one_step::*, one_tick::*, run_facts::*};
use crate::stealing::spec::{assumptions::*, state::*, steps::*};

// PART 4 OF THE PROOF: a task that is somewhere in the runtime is polled in time, however often it is stolen.

verus! {

/// Between states i and k, some worker logged a poll of tid.
pub open spec fn was_polled_between(run: Run, tid: TaskId, i: int, k: int) -> bool {
  exists |w: WorkerId| #[trigger] run[0].has_worker(w)
    && has_poll_task_for_id_after(log_at(run, w, k), tid, log_at(run, w, i).len() as int)
}

pub proof fn polled_since_earlier(run: Run, tid: TaskId, i: int, i2: int, k: int)
  requires
    keeps_the_rules(run),
    0 <= i <= i2 <= k < run.len(),
    was_polled_between(run, tid, i2, k),
  ensures
    was_polled_between(run, tid, i, k),
{
  let w = choose |w: WorkerId| #[trigger] run[0].has_worker(w)
    && has_poll_task_for_id_after(log_at(run, w, k), tid, log_at(run, w, i2).len() as int);
  logs_only_grow(run, w, i, i2);
  let l = log_at(run, w, k);
  let x = choose |x: int| #![trigger l[x]] log_at(run, w, i2).len() <= x < l.len() && is_poll_task_for_id_at(l, x, tid);
  assert(log_at(run, w, i).len() <= x && l[x] == l[x]);
}

/// The longest wait, in units of `max_tick_time`. It is one more if tid is not in a thief's hands but in a queue, whose worker just began a tick.
pub open spec fn n_waits(n: int, carried: bool) -> int {
  2 * n + if carried { 1int } else { 2 }
}

/// What it says: tid waits with n others ahead of it, or a thief carries it with n ahead of it. Then it is polled within
/// 2 * n + 2 times `max_tick_time`.
///
/// Why: by the next begin of a tick of that worker, tid was polled, or fewer are ahead of it, or it was stolen. A steal alone need not
/// lower the number, but by the next begin after it, the first stolen task is gone. So two ticks lower it by one.
pub proof fn polled_in_time(run: Run, tid: TaskId, w: WorkerId, i: int, end: int, n: int, carried: bool) -> (k: int)
  requires
    keeps_the_rules(run),
    no_tick_takes_longer(run),
    run[0].has_worker(w),
    0 <= i <= end < run.len(),
    n >= 0,
    carried ==> is_carried(run[i], tid, w, n),
    !carried ==> waits_at(run[i], tid, w, n) && begins_at(run, w, i),
    run[end].time >= run[i].time + run[0].limits.max_tick_time * n_waits(n, carried),
    !is_finished(run[end], tid),
  ensures
    i <= k <= end,
    was_polled_between(run, tid, i, k),
    run[k].time <= run[i].time + run[0].limits.max_tick_time * n_waits(n, carried),
  decreases n_waits(n, carried),
{
  let t = run[0].limits.max_tick_time as int;
  let all = n_waits(n, carried);
  assert(t * all >= t) by (nonlinear_arith) requires t >= 0, all >= 1;
  let j = next_begin(run, w, i, end);
  at_a_begin(run, w, j);
  unfinished_before(run, tid, j, end);
  let r = if carried { while_carried(run, tid, w, i, j, n) } else { a_whole_tick(run, tid, w, i, j, n) };
  let (k, v, m) = r;
  let most = if carried { n - 1 } else { n };
  if moved_on(run, tid, w, i, j, r, most) {
    what_stays(run, i, k);
    what_stays(run, 0, k);
    what_stays(run, k, j);
    if is_polled_by(run[k], tid, w) {
      if k < j {
        it_is_polled(run, tid, w, k, j);
        assert(run[0].has_worker(w));
        assert(was_polled_between(run, tid, k, j));
        polled_since_earlier(run, tid, i, k, j);
      } else {
        assert(is_free(run[j].workers[w]));
        assert(false);
      }
      j
    } else {
      let rest = n_waits(m, true);
      assert(t + t * rest <= t * all) by (nonlinear_arith) requires t >= 0, rest + 1 <= all;
      let at = polled_in_time(run, tid, v, k, end, m, true);
      polled_since_earlier(run, tid, i, k, at);
      at
    }
  } else {
    assert(!is_carried(run[j], tid, w, n) || !carried) by { assert(run[j].workers[w].carries.len() == 0); }
    let rest = n_waits(m, false);
    assert(t + t * rest <= t * all) by (nonlinear_arith) requires t >= 0, rest + 1 <= all;
    let at = polled_in_time(run, tid, w, j, end, m, false);
    polled_since_earlier(run, tid, i, j, at);
    at
  }
}

/// The longest wait of a task that is somewhere in the runtime.
pub open spec fn longest_wait(limits: Limits) -> nat {
  limits.max_tick_time * (2 * limits.max_local_q + 1)
}

/// What it says: a task that is somewhere at state i is polled within `longest_wait`. Why: at the next begin of a tick of the
/// worker that has it, fewer than `max_local_q` are ahead of it, and no stolen tasks can get before it any more. Then `polled_in_time`.
pub proof fn task_is_polled(run: Run, tid: TaskId, i: int, end: int) -> (k: int)
  requires
    keeps_the_rules(run),
    environment_ok(run, tid),
    0 <= i <= end < run.len(),
    is_somewhere(run[i], tid),
    run[end].time >= run[i].time + longest_wait(run[0].limits),
    !is_finished(run[end], tid),
  ensures
    i <= k <= end,
    was_polled_between(run, tid, i, k),
    run[k].time <= run[i].time + longest_wait(run[0].limits),
{
  let t = run[0].limits.max_tick_time as int;
  let q = run[0].limits.max_local_q as int;
  let all = 2 * q + 1;
  assert(t * all >= t) by (nonlinear_arith) requires t >= 0, all >= 1;
  what_stays(run, 0, i);
  let w = choose |w: WorkerId| #[trigger] run[i].has_worker(w)
    && (waiting(run[i].workers[w]).contains(tid) || run[i].workers[w].carries.contains(tid) || has_in_hand(run[i].workers[w], tid));
  assert(run[0].has_worker(w));
  let j = next_begin(run, w, i, end);
  at_a_begin(run, w, j);
  unfinished_before(run, tid, j, end);
  if is_polled_by(run[i], tid, w) {
    it_is_polled(run, tid, w, i, j);
    j
  } else if run[i].workers[w].carries.contains(tid) {
    carried_task_is_polled(run, tid, w, i, end)
  } else {
    let (k, v, m) = until_the_next_begin(run, tid, w, i, j);
    if waiting(run[j].workers[w]).contains(tid) {
      what_stays(run, 0, j);
      assert(run[j].has_worker(w) && polls_are_limited(run[j], tid));
      let n = waiting(run[j].workers[w]).index_of(tid);
      assert(waits_at(run[j], tid, w, n) && n < q);
      let rest = n_waits(n, false);
      assert(t + t * rest <= t * all) by (nonlinear_arith) requires t >= 0, rest + 1 <= all;
      let at = polled_in_time(run, tid, w, j, end, n, false);
      polled_since_earlier(run, tid, i, j, at);
      at
    } else {
      what_stays(run, i, k);
      what_stays(run, 0, k);
      what_stays(run, k, j);
      if is_polled_by(run[k], tid, w) {
        assert(k < j) by { assert(is_free(run[j].workers[w])); }
        it_is_polled(run, tid, w, k, j);
        assert(was_polled_between(run, tid, k, j));
        polled_since_earlier(run, tid, i, k, j);
        j
      } else {
        assert(run[k].has_worker(v) && polls_are_limited(run[k], tid));
        assert(run[k].workers[v].carries.contains(tid));
        assert(m < q);
        let rest = n_waits(m, true);
        assert(t + t * rest <= t * all) by (nonlinear_arith) requires t >= 0, rest + 1 <= all;
        let at = polled_in_time(run, tid, v, k, end, m, true);
        polled_since_earlier(run, tid, i, k, at);
        at
      }
    }
  }
}

proof fn carried_task_is_polled(run: Run, tid: TaskId, w: WorkerId, i: int, end: int) -> (k: int)
  requires
    keeps_the_rules(run),
    environment_ok(run, tid),
    0 <= i <= end < run.len(),
    run[0].has_worker(w) && run[i].has_worker(w),
    run[i].workers[w].carries.contains(tid),
    run[end].time >= run[i].time + longest_wait(run[0].limits),
    !is_finished(run[end], tid),
  ensures
    i <= k <= end,
    was_polled_between(run, tid, i, k),
    run[k].time <= run[i].time + longest_wait(run[0].limits),
{
  let t = run[0].limits.max_tick_time as int;
  let all = 2 * run[0].limits.max_local_q + 1;
  what_stays(run, 0, i);
  assert(polls_are_limited(run[i], tid));
  let n = run[i].workers[w].carries.index_of(tid);
  let rest = n_waits(n, true);
  assert(t * rest <= t * all) by (nonlinear_arith) requires t >= 0, rest <= all;
  polled_in_time(run, tid, w, i, end, n, true)
}

}
