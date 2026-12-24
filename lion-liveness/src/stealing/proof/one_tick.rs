use vstd::prelude::*;
use crate::composed::spec::types::TaskId;
use crate::executor::invariants::{fifo_task_selection::*, tick_has_all_turns::*, valid_task_polling::*};
use crate::executor::spec::events::*;
use crate::executor::spec::log::*;
use crate::stealing::proof::{one_step::*, run_facts::*};
use crate::stealing::spec::{state::*, steps::*};

// PART 3 OF THE PROOF: when a worker begins its next tick, one task fewer is ahead of ours, or ours was polled or stolen.

verus! {

// === In hand ===

/// What it says: w polls tid at state i. When it begins its next tick, or no longer has tid, at j, its log has this poll. Why: it
/// logs nothing else before.
pub proof fn it_is_polled(run: Run, tid: TaskId, w: WorkerId, i: int, j: int)
  requires
    keeps_the_rules(run),
    run[0].has_worker(w),
    0 <= i < j < run.len(),
    begins_at(run, w, j) || !has_task(run[j].workers[w], tid),
    is_polled_by(run[i], tid, w),
    !is_finished(run[j], tid),
  ensures
    has_poll_task_for_id_after(log_at(run, w, j), tid, log_at(run, w, i).len() as int),
{
  if !begins_at(run, w, j) {
    still_polls_or_did(run, tid, w, i, j);
    return;
  }
  at_a_begin(run, w, j);
  unfinished_before(run, tid, j - 1, j);
  still_polls_or_did(run, tid, w, i, j - 1);
  if has_poll_task_for_id_after(log_at(run, w, j - 1), tid, log_at(run, w, i).len() as int) {
    let l = log_at(run, w, j - 1);
    let x = choose |x: int| #![trigger l[x]] log_at(run, w, i).len() <= x < l.len() && is_poll_task_for_id_at(l, x, tid);
    assert(log_at(run, w, j)[x] == l[x]);
  }
}

/// What it says: w took tid out of its queue, and now logs a poll. Then it is the poll of tid. Why: all that it took before the polled task had
/// finished, and tid has not.
proof fn the_poll_is_of_ours(s: RuntimeState, s2: RuntimeState, w: WorkerId, e: ExecutorEvent, tid: TaskId, per_tick: nat)
  requires
    s2.has_worker(w),
    s.workers[w].taken > 0,
    worker_ok(s.workers[w], per_tick),
    worker_ok(s2.workers[w], per_tick),
    s2.workers[w].log == s.workers[w].log.push(e),
    is_poll_task(e) && get_poll_consumed(e) == s.workers[w].taken,
    has_in_hand(s.workers[w], tid),
    !is_finished(s2, tid),
  ensures
    get_poll_task_id(e) == tid,
{
  let (a, l) = (s.workers[w], s2.workers[w].log);
  let x = a.log.len() as int;
  let rule = fifo_task_selection();
  assert((rule.acceptance)(l, x));
  assert((rule.validity)(l, x));
  assert(a.log =~= l.subrange(0, x));
  fifo_queue_prefix_preserved(a.log, l, x);
  let q = fifo_queue_at(a.log, x);
  let k = choose |k: int| 0 <= k < a.taken && k < q.len() && #[trigger] q[k] == tid;
  if tid_returned_ready_before(l, x, tid) {
    let y = choose |y: int| #![trigger l[y]] 0 <= y < x && is_poll_task_at(l, y) && get_poll_task_id(l[y]) == tid
      && get_poll_result(l[y]) == crate::executor::spec::types::PollResult::<()>::Ready(());
    assert(s2.has_worker(w) && is_poll_ready_for_id_at(s2.workers[w].log, y, tid));
  }
  assert(q[k] == tid);
}

proof fn still_polls_or_did(run: Run, tid: TaskId, w: WorkerId, i: int, j: int)
  requires
    keeps_the_rules(run),
    run[0].has_worker(w),
    0 <= i <= j < run.len(),
    is_polled_by(run[i], tid, w),
    !is_finished(run[j], tid),
  ensures
    ({
      ||| log_at(run, w, j) == log_at(run, w, i) && is_polled_by(run[j], tid, w)
      ||| has_poll_task_for_id_after(log_at(run, w, j), tid, log_at(run, w, i).len() as int)
    }),
  decreases j - i,
{
  hide(worker_ok);
  let from = log_at(run, w, i).len() as int;
  if i < j {
    unfinished_before(run, tid, j - 1, j);
    still_polls_or_did(run, tid, w, i, j - 1);
    rules_at(run, w, j - 1);
    rules_at(run, w, j);
    let step = step_at(run, j - 1);
    let (a, b) = (run[j - 1].workers[w], run[j].workers[w]);
    one_event_at_most(run, w, j - 1);
    who_owns_it(run[j - 1], run[j], step, tid, w);
    if has_poll_task_for_id_after(a.log, tid, from) {
      let x = choose |x: int| #![trigger a.log[x]] from <= x < a.log.len() && is_poll_task_for_id_at(a.log, x, tid);
      assert(b.log[x] == a.log[x]);
    } else if step is Logs && step->Logs_w == w {
      let e = step->Logs_e;
      let x = a.log.len() as int;
      assert(polls_now(a) && is_poll_task(e) && b.log[x] == e);
      if a.taken > 0 { the_poll_is_of_ours(run[j - 1], run[j], w, e, tid, run[0].limits.per_tick); }
      assert(is_poll_task_for_id_at(b.log, x, tid));
    }
  }
}

// === In the queue ===

/// Since state i, w has polled nothing, found nothing empty, and begun no tick.
pub open spec fn did_nothing(run: Run, w: WorkerId, i: int, j: int) -> bool {
  let l = log_at(run, w, j);
  forall |x: int| log_at(run, w, i).len() <= x < l.len()
    ==> !is_poll_task(#[trigger] l[x]) && !is_found_empty(l[x]) && !is_tick_begin(l[x])
}

/// Where tid is at state j, or was at some state k between i and j, if it waited at w with n others ahead of it.
pub open spec fn moved_on(run: Run, tid: TaskId, w: WorkerId, i: int, j: int, r: (int, WorkerId, int), n: int) -> bool {
  let (k, v, m) = r;
  &&& i < k <= j
  &&& is_carried(run[k], tid, v, m) && m <= n || is_polled_by(run[k], tid, w)
}

/// What it says: until w's next tick, tid waits there with fewer ahead of it, or as many and w did nothing yet. Or it was stolen, or taken
/// for its poll. Why: step by step.
pub proof fn while_it_waits(run: Run, tid: TaskId, w: WorkerId, i: int, j: int, n: int) -> (r: (int, WorkerId, int))
  requires
    keeps_the_rules(run),
    run[0].has_worker(w),
    0 <= i <= j < run.len(),
    waits_at(run[i], tid, w, n),
    is_free(run[i].workers[w]),
    forall |m: int| i < m <= j ==> !#[trigger] begins_at(run, w, m),
  ensures
    ({
      ||| waits_at(run[j], tid, w, r.2) && (r.2 < n || r.2 == n && did_nothing(run, w, i, j) && is_free(run[j].workers[w]))
      ||| moved_on(run, tid, w, i, j, r, n)
    }),
  decreases j - i,
{
  if i == j {
    (i, w, n)
  } else {
    let r = while_it_waits(run, tid, w, i, j - 1, n);
    if moved_on(run, tid, w, i, j - 1, r, n) {
      r
    } else {
      rules_at(run, w, j - 1);
      let step = step_at(run, j - 1);
      one_event_at_most(run, w, j - 1);
      let (a, b) = (run[j - 1].workers[w], run[j].workers[w]);
      let (v, m) = a_step_while_it_waits(run[j - 1], run[j], step, tid, w, r.2, run[0].limits.per_tick);
      if v == w && waits_at(run[j], tid, w, m) && m == n {
        assert(!begins_at(run, w, j));
        assert(waiting(a).len() > 0);
        if b.log != a.log { assert(b.log.last() == b.log[a.log.len() as int]); }
        assert forall |x: int| log_at(run, w, i).len() <= x < b.log.len() implies
          !is_poll_task(#[trigger] b.log[x]) && !is_found_empty(b.log[x]) && !is_tick_begin(b.log[x]) by {
          if x < a.log.len() { assert(b.log[x] == a.log[x]); }
        }
      }
      (j, v, m)
    }
  }
}

proof fn no_polls_to_count(l: Log, start: int, end: int)
  requires
    0 <= start <= end <= l.len(),
    forall |x: int| start <= x < end ==> !is_poll_task(#[trigger] l[x]),
  ensures
    count_poll_tasks_in_range(l, start, end) == 0,
  decreases end - start,
{
  if start < end {
    assert(!is_poll_task(l[start]));
    no_polls_to_count(l, start + 1, end);
    assert(!is_poll_task(l[end - 1]));
    no_polls_to_count(l, start, end - 1);
  }
}

pub proof fn last_begin_is(l: Log, b: int, e: int)
  requires
    0 <= b <= e < l.len(),
    is_tick_begin(l[b]),
    forall |x: int| b < x <= e ==> !is_tick_begin(#[trigger] l[x]),
  ensures
    find_last_tick_begin(l, e) == b,
  decreases e - b,
{
  if b < e {
    assert(!is_tick_begin(l[e]));
    last_begin_is(l, b, e - 1);
  }
}

/// What it says: w began a tick at i, and begins the next one at j. Then tid waits there with at least one fewer ahead of it, or it was
/// stolen, or taken for its poll. Why: a tick polls something, or finds the queue empty. It was not empty, and each poll takes out at least one.
pub proof fn a_whole_tick(run: Run, tid: TaskId, w: WorkerId, i: int, j: int, n: int) -> (r: (int, WorkerId, int))
  requires
    keeps_the_rules(run),
    run[0].has_worker(w),
    0 <= i < j,
    begins_at(run, w, i),
    begins_at(run, w, j),
    forall |m: int| i < m < j ==> !#[trigger] begins_at(run, w, m),
    waits_at(run[i], tid, w, n),
  ensures
    waits_at(run[j], tid, w, r.2) && r.2 < n || moved_on(run, tid, w, i, j, r, n),
{
  at_a_begin(run, w, i);
  at_a_begin(run, w, j);
  let r = while_it_waits(run, tid, w, i, j - 1, n);
  if moved_on(run, tid, w, i, j - 1, r, n) {
    r
  } else {
    let per_tick = run[0].limits.per_tick;
    rules_at(run, w, j - 1);
    let step = step_at(run, j - 1);
    let (v, m) = a_step_while_it_waits(run[j - 1], run[j], step, tid, w, r.2, per_tick);
    if r.2 == n {
      let l = log_at(run, w, j - 1);
      let begin = log_at(run, w, i).len() - 1;
      let e = l.len() - 1;
      logs_only_grow(run, w, i, j - 1);
      assert(l[begin] == log_at(run, w, i)[begin]);
      assert(is_tick_end(l[e]) && begin < e);
      let rule = tick_has_all_turns(per_tick);
      assert((rule.acceptance)(l, e));
      assert((rule.validity)(l, e));
      last_begin_is(l, begin, e);
      assert forall |x: int| begin <= x < e implies !is_poll_task(#[trigger] l[x]) && !is_found_empty(l[x]) by { }
      no_polls_to_count(l, begin, e);
      assert(!finds_empty_between(l, begin, e));
      assert(false);
    }
    (j, v, m)
  }
}

/// What it says: tid is in w's queue at state i. At w's next begin of a tick, at j, it waits there, or it was stolen or taken for its poll
/// before. Why: the same steps. How many are ahead of it does not matter here, as w may put stolen tasks before it.
pub proof fn until_the_next_begin(run: Run, tid: TaskId, w: WorkerId, i: int, j: int) -> (r: (int, WorkerId, int))
  requires
    keeps_the_rules(run),
    run[0].has_worker(w),
    0 <= i <= j < run.len(),
    waiting(run[i].workers[w]).contains(tid) && owns(run[i].workers[w], tid),
  ensures
    ({
      let (k, v, m) = r;
      ||| waiting(run[j].workers[w]).contains(tid) && owns(run[j].workers[w], tid)
      ||| i < k <= j && (is_carried(run[k], tid, v, m) || is_polled_by(run[k], tid, w))
    }),
  decreases j - i,
{
  if i == j {
    (i, w, 0)
  } else {
    let r = until_the_next_begin(run, tid, w, i, j - 1);
    if waiting(run[j - 1].workers[w]).contains(tid) && owns(run[j - 1].workers[w], tid) {
      rules_at(run, w, j - 1);
      let step = step_at(run, j - 1);
      let n = waiting(run[j - 1].workers[w]).index_of(tid);
      let (v, m) = a_step_in_the_queue(run[j - 1], run[j], step, tid, w, n, run[0].limits.per_tick);
      (j, v, m)
    } else {
      r
    }
  }
}

// === In a thief's hands ===

/// What it says: w carries tid at state i, with n others ahead of it. When w begins its next tick, at j, tid waits there with fewer ahead of
/// it, or it was stolen again with fewer ahead of it, or taken for its poll. Why: a thief puts all down before it does anything else.
pub proof fn while_carried(run: Run, tid: TaskId, w: WorkerId, i: int, j: int, n: int) -> (r: (int, WorkerId, int))
  requires
    keeps_the_rules(run),
    run[0].has_worker(w),
    0 <= i <= j < run.len(),
    is_carried(run[i], tid, w, n),
  ensures
    ({
      ||| is_carried(run[j], tid, w, n)
      ||| waits_at(run[j], tid, w, r.2) && r.2 < n
      ||| moved_on(run, tid, w, i, j, r, n - 1)
    }),
  decreases j - i,
{
  if i == j {
    (i, w, n)
  } else {
    let r = while_carried(run, tid, w, i, j - 1, n);
    if moved_on(run, tid, w, i, j - 1, r, n - 1) {
      r
    } else {
      rules_at(run, w, j - 1);
      let step = step_at(run, j - 1);
      let per_tick = run[0].limits.per_tick;
      if is_carried(run[j - 1], tid, w, n) {
        a_step_while_carried(run[j - 1], run[j], step, tid, w, n, per_tick);
        (j, w, n - 1)
      } else {
        let (v, m) = a_step_while_it_waits(run[j - 1], run[j], step, tid, w, r.2, per_tick);
        (j, v, m)
      }
    }
  }
}

}
