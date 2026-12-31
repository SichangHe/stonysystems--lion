use vstd::prelude::*;
use crate::composed::spec::types::TaskId;
use crate::executor::spec::log::*;
use crate::stealing::proof::{one_step::*, one_tick::*, run_facts::*};
use crate::stealing::spec::{assumptions::*, state::*, steps::*, theorem::*};

// PART 4 OF THE PROOF: a task that is somewhere in the runtime is polled after a limited number of ticks, however often it is stolen.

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

/// What it says: tid waits with n others ahead of it, or a thief carries it with n ahead of it. Then it is polled within
/// n + 1 ticks of its owner.
///
/// Why: when that worker begins its next tick, tid was polled, or fewer are ahead of it. If tid was stolen before, no tick was counted
/// since, and when the thief begins its next tick, the first stolen task is gone.
#[verifier::rlimit(40)]
pub proof fn polled_in_time(run: Run, tid: TaskId, w: WorkerId, i: int, end: int, n: int, carried: bool) -> (k: int)
  requires
    keeps_the_rules(run),
    has_one_owner(run[0], tid),
    run[0].has_worker(w),
    0 <= i <= end < run.len(),
    n >= 0,
    carried ==> is_carried(run[i], tid, w, n),
    !carried ==> waits_at(run[i], tid, w, n) && begins_at(run, w, i),
    ticks_of_task(run, tid, end) >= ticks_of_task(run, tid, i) + n + 1,
    !is_finished(run[end], tid),
  ensures
    i <= k <= end,
    was_polled_between(run, tid, i, k),
    ticks_of_task(run, tid, k) <= ticks_of_task(run, tid, i) + n + 1,
  decreases n, if carried { 0int } else { 1 },
{
  if carried {
    assert(run[i].workers[w].carries.contains(tid));
  } else {
    at_a_begin(run, w, i);
    assert(waiting(run[i].workers[w]).contains(tid));
  }
  let j = next_turn(run, tid, w, i, end);
  let still = begins_at(run, w, j);
  if still { at_a_begin(run, w, j); }
  unfinished_before(run, tid, j, end);
  let r = if carried {
    while_carried(run, tid, w, i, j, n)
  } else if still {
    a_whole_tick(run, tid, w, i, j, n)
  } else {
    while_it_waits(run, tid, w, i, j, n)
  };
  if !still {
    assert(!is_carried(run[j], tid, w, n)) by {
      if is_carried(run[j], tid, w, n) { assert(run[j].workers[w].carries.contains(tid)); }
    }
    assert(!waits_at(run[j], tid, w, r.2)) by {
      if waits_at(run[j], tid, w, r.2) { assert(waiting(run[j].workers[w]).contains(tid)); }
    }
  }
  let (k, v, m) = r;
  let most = if carried { n - 1 } else { n };
  if moved_on(run, tid, w, i, j, r, most) {
    ticks_only_grow(run, tid, i, k);
    what_stays(run, 0, k);
    ticks_only_grow(run, tid, k, j);
    if is_polled_by(run[k], tid, w) {
      if k < j {
        it_is_polled(run, tid, w, k, j);
        assert(run[0].has_worker(w));
        assert(was_polled_between(run, tid, k, j));
        polled_since_earlier(run, tid, i, k, j);
      } else {
        assert(is_free(run[j].workers[w]) || !has_in_hand(run[j].workers[w], tid));
        assert(false);
      }
      j
    } else {
      if k < j {
        ticks_only_grow(run, tid, k, j - 1);
      } else if still {
        // w began a tick at j, so it had tid until then. Nobody else can carry it.
        what_stays(run, 0, j - 1);
        assert(run[j - 1].has_worker(w));
        let step = step_at(run, j - 1);
        who_owns_it(run[j - 1], run[j], step, tid, w);
        one_owner(run, tid, j);
        what_stays(run, 0, j);
        assert(run[j].has_worker(w) && run[j].has_worker(v));
        assert(run[j].workers[v].carries.contains(tid));
        assert(owns(run[j].workers[v], tid));
        assert(false);
      }
      assert(ticks_of_task(run, tid, k) == ticks_of_task(run, tid, i));
      assert(run[k].workers[v].carries.contains(tid));
      let at = polled_in_time(run, tid, v, k, end, m, true);
      polled_since_earlier(run, tid, i, k, at);
      at
    }
  } else {
    assert(!is_carried(run[j], tid, w, n) || !carried) by { assert(run[j].workers[w].carries.len() == 0); }
    let at = polled_in_time(run, tid, w, j, end, m, false);
    polled_since_earlier(run, tid, i, j, at);
    at
  }
}

/// What it says: a task that is somewhere at state i is polled within `ticks_in_queues`. Why: at the next begin of a tick of the
/// worker that has it, fewer than `max_local_q` are ahead of it, and no stolen tasks can get before it any more. Then `polled_in_time`.
pub proof fn task_is_polled(run: Run, tid: TaskId, i: int, end: int) -> (k: int)
  requires
    keeps_the_rules(run),
    environment_ok(run, tid),
    has_one_owner(run[0], tid),
    0 <= i <= end < run.len(),
    is_somewhere(run[i], tid),
    ticks_of_task(run, tid, end) >= ticks_of_task(run, tid, i) + ticks_in_queues(run[0].limits),
    !is_finished(run[end], tid),
  ensures
    i <= k <= end,
    was_polled_between(run, tid, i, k),
    ticks_of_task(run, tid, k) <= ticks_of_task(run, tid, i) + ticks_in_queues(run[0].limits),
{
  hide(keeps_the_rules);
  hide(has_one_owner);
  hide(owns);
  hide(worker_ok);
  let q = run[0].limits.max_local_q as int;
  what_stays(run, 0, i);
  let w = choose |w: WorkerId| #[trigger] run[i].has_worker(w)
    && has_task(run[i].workers[w], tid);
  assert(run[0].has_worker(w));
  let j = next_turn(run, tid, w, i, end);
  if begins_at(run, w, j) { at_a_begin(run, w, j); }
  unfinished_before(run, tid, j, end);
  if is_polled_by(run[i], tid, w) {
    it_is_polled(run, tid, w, i, j);
    j
  } else if run[i].workers[w].carries.contains(tid) {
    carried_task_is_polled(run, tid, w, i, end)
  } else {
    let (k, v, m) = until_the_next_begin(run, tid, w, i, j);
    if waiting(run[j].workers[w]).contains(tid) && owns(run[j].workers[w], tid) {
      what_stays(run, 0, j);
      assert(run[j].has_worker(w) && polls_are_limited(run[j], tid));
      let n = waiting(run[j].workers[w]).index_of(tid);
      assert(waits_at(run[j], tid, w, n) && n < q);
      let at = polled_in_time(run, tid, w, j, end, n, false);
      polled_since_earlier(run, tid, i, j, at);
      at
    } else {
      ticks_only_grow(run, tid, i, k);
      what_stays(run, 0, k);
      ticks_only_grow(run, tid, k, j);
      if is_polled_by(run[k], tid, w) {
        assert(k < j) by {
          if k == j { assert(has_task(run[j].workers[w], tid) && has_in_hand(run[j].workers[w], tid)); }
        }
        it_is_polled(run, tid, w, k, j);
        assert(was_polled_between(run, tid, k, j));
        polled_since_earlier(run, tid, i, k, j);
        j
      } else {
        assert(run[k].has_worker(v) && polls_are_limited(run[k], tid));
        assert(run[k].workers[v].carries.contains(tid));
        assert(m < q);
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
    has_one_owner(run[0], tid),
    0 <= i <= end < run.len(),
    run[0].has_worker(w) && run[i].has_worker(w),
    run[i].workers[w].carries.contains(tid),
    ticks_of_task(run, tid, end) >= ticks_of_task(run, tid, i) + ticks_in_queues(run[0].limits),
    !is_finished(run[end], tid),
  ensures
    i <= k <= end,
    was_polled_between(run, tid, i, k),
    ticks_of_task(run, tid, k) <= ticks_of_task(run, tid, i) + ticks_in_queues(run[0].limits),
{
  what_stays(run, 0, i);
  assert(polls_are_limited(run[i], tid));
  let n = run[i].workers[w].carries.index_of(tid);
  polled_in_time(run, tid, w, i, end, n, true)
}

}
