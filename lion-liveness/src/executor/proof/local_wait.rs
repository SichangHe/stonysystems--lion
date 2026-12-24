use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use crate::executor::{executor_module_spec, executor_progress};
#[cfg(verus_keep_ghost)]
use crate::executor::invariants::{executor_inv, Numbers};
#[cfg(verus_keep_ghost)]
use crate::executor::invariants::fifo_task_selection::*;
#[cfg(verus_keep_ghost)]
use crate::executor::invariants::looks_at_global_queue::looks_first_rarely;
#[cfg(verus_keep_ghost)]
use crate::executor::invariants::tick_polls_if_runnable::tick_polls_if_runnable;
#[cfg(verus_keep_ghost)]
use crate::executor::invariants::valid_task_polling::*;
#[cfg(verus_keep_ghost)]
use crate::executor::proof::progress::*;
#[cfg(verus_keep_ghost)]
use crate::executor::proof::queue_bound_single_state::queue_bound_at;
#[allow(unused_imports)]
use crate::executor::spec::events::*;
use crate::executor::spec::log::*;
use crate::executor::spec::types::*;
#[cfg(verus_keep_ghost)]
use crate::framework::async_contract::*;
#[cfg(verus_keep_ghost)]
use crate::framework::module_spec::*;

// The wait in the local queue: a task there is polled within `local_wait` ticks.

verus! {

/// Every tick polls something, so it takes one tick for each of the up to b entries in line. But
/// a task from the global queue goes before them once in `every` polls, which is once more for
/// each `every - 1` entries, and once at the start.
pub open spec fn local_wait(b: nat, every: nat) -> nat {
  if every >= 2 { b + b / ((every - 1) as nat) + 1 } else { 0 }
}

pub open spec fn tid_in_fifo_queue_at(l: Log, i: int, tid: TID) -> bool {
  let queue = fifo_queue_at(l, i);
  exists |k: int| 0 <= k < queue.len() && #[trigger] queue[k] == tid
}

// === The last poll ===

proof fn find_last_poll_scan(l: Log, tid: TID, pos: int, best: int)
  requires
    0 <= best < pos <= l.len(),
    is_poll_task_for_id_at(l, best, tid),
    forall |j: int| best < j < pos ==> !is_poll_task_for_id_at(l, j, tid),
  ensures
    exists |i: int| 0 <= i < l.len() && is_poll_task_for_id_at(l, i, tid)
      && forall |j: int| i < j < l.len() ==> !is_poll_task_for_id_at(l, j, tid),
  decreases l.len() - pos,
{
  if pos == l.len() {
  } else if is_poll_task_for_id_at(l, pos, tid) {
    find_last_poll_scan(l, tid, pos + 1, pos);
  } else {
    find_last_poll_scan(l, tid, pos + 1, best);
  }
}

pub proof fn last_poll_idx_properties(l: Log, tid: TID)
  requires
    has_poll_for_id(l, tid),
  ensures
    ({
      let idx = last_poll_idx_for_id(l, tid);
      0 <= idx < l.len() && is_poll_task_for_id_at(l, idx, tid)
        && forall |j: int| idx < j < l.len() ==> !is_poll_task_for_id_at(l, j, tid)
    }),
{
  let first: int = choose |i: int|
    #![trigger l[i]] 0 <= i < l.len() && is_poll_task_for_id_at(l, i, tid);
  find_last_poll_scan(l, tid, first + 1, first);
}

// === Finished tasks ===

/// An unfinished task that is not polled in [start, end) is unfinished at end.
pub proof fn not_finished_extends(l: Log, tid: TID, start: int, end: int)
  requires
    0 <= start <= end <= l.len(),
    !tid_returned_ready_before(l, start, tid),
    forall |j: int| start <= j < end ==> !#[trigger] is_poll_task_for_id_at(l, j, tid),
  ensures
    !tid_returned_ready_before(l, end, tid),
{
  if tid_returned_ready_before(l, end, tid) {
    let j = choose |j: int| #![trigger l[j]] 0 <= j < end && is_poll_task_at(l, j)
      && get_poll_task_id(l[j]) == tid && get_poll_result(l[j]) == PollResult::<()>::Ready(());
    assert(is_poll_task_for_id_at(l, j, tid));
  }
}

/// A task whose last poll returned Pending never returned Ready: after a Ready,
/// valid_task_polling makes every later poll Invalid.
pub proof fn last_pending_not_finished(l: Log, tid: TID, c: Numbers)
  requires
    executor_inv(l, c),
    last_poll_is_pending(l, tid),
  ensures
    !tid_returned_ready_before(l, l.len() as int, tid),
{
  last_poll_idx_properties(l, tid);
  let p = last_poll_idx_for_id(l, tid);
  if tid_returned_ready_before(l, l.len() as int, tid) {
    let j = choose |j: int| #![trigger l[j]] 0 <= j < l.len() && is_poll_task_at(l, j)
      && get_poll_task_id(l[j]) == tid && get_poll_result(l[j]) == PollResult::<()>::Ready(());
    assert(is_poll_task_for_id_at(l, j, tid));
    let v = valid_task_polling();
    assert((v.acceptance)(l, p));
    assert((v.validity)(l, p));
  }
}

/// fifo_task_selection, instantiated at one PollTask.
pub proof fn poll_ok_from_inv(l: Log, i: int, c: Numbers)
  requires
    executor_inv(l, c),
    is_poll_task_at(l, i),
  ensures
    poll_ok_at(l, i, get_poll_task_id(l[i]), get_poll_consumed(l[i])),
{
  let fts = fifo_task_selection();
  assert((fts.acceptance)(l, i));
  assert((fts.validity)(l, i));
}

// === One event ===

/// A task that joins at an event is in the queue after it.
pub proof fn joining_adds_tid_to_queue(l: Log, tid: TID, idx: int)
  requires
    task_joins_at(l, idx, tid),
  ensures
    tid_in_fifo_queue_at(l, idx + 1, tid),
{
  let queue_after = fifo_queue_at(l, idx + 1);
  let added = ids(get_joined(l[idx]));
  let k: int = choose |k: int| 0 <= k < added.len() && added[k] == tid;
  if is_look_first(l[idx]) {
    assert(queue_after[k] == tid);
  } else {
    assert(queue_after[queue_after.len() - added.len() + k] == tid);
  }
}

/// How much an event of the worker moves the entry at `pos` back or forth: a poll moves it
/// forward by at least one, a look first moves it back by at most one, and nothing else moves it.
proof fn position_after_step(l: Log, tid: TID, i: int, pos: int, c: Numbers) -> (next: int)
  requires
    executor_inv(l, c),
    0 <= i < l.len(),
    0 <= pos < fifo_queue_at(l, i).len(),
    fifo_queue_at(l, i)[pos] == tid,
    !tid_returned_ready_before(l, i, tid),
    !is_poll_task_for_id_at(l, i, tid),
  ensures
    0 <= next < fifo_queue_at(l, i + 1).len(),
    fifo_queue_at(l, i + 1)[next] == tid,
    is_poll_task_at(l, i) ==> next <= pos - 1,
    is_look_first_at(l, i) ==> next <= pos + 1,
    !is_poll_task_at(l, i) && !is_look_first_at(l, i) ==> next == pos,
{
  let q = fifo_queue_at(l, i);
  let e = l[i];
  if is_poll_task(e) {
    // The poll uses up tid's entry only if it polls tid, or tid has finished.
    poll_ok_from_inv(l, i, c);
    let used = get_poll_consumed(e);
    assert(pos >= used) by {
      if pos < used - 1 { assert(tid_returned_ready_before(l, i, q[pos])); }
    }
    assert(fifo_queue_at(l, i + 1)[pos - used] == tid);
    pos - used
  } else if is_look_first(e) {
    let next = pos + get_joined(e).len();
    assert(fifo_queue_at(l, i + 1)[next as int] == tid);
    next as int
  } else {
    assert(fifo_queue_at(l, i + 1)[pos] == tid);
    pos
  }
}

pub proof fn tid_preserved_in_queue_step(l: Log, tid: TID, i: int, c: Numbers)
  requires
    executor_inv(l, c),
    0 <= i < l.len(),
    tid_in_fifo_queue_at(l, i, tid),
    !tid_returned_ready_before(l, i, tid),
    !is_poll_task_for_id_at(l, i, tid),
  ensures
    tid_in_fifo_queue_at(l, i + 1, tid),
{
  let q = fifo_queue_at(l, i);
  let k: int = choose |k: int| 0 <= k < q.len() && q[k] == tid;
  let next = position_after_step(l, tid, i, k, c);
}

/// Unfinished tid in the queue at start is either polled in [start, end), or still in the queue
/// and unfinished at end.
pub proof fn tid_survives_or_polled_in_range(l: Log, tid: TID, start: int, end: int, c: Numbers)
  requires
    executor_inv(l, c),
    0 <= start <= end <= l.len(),
    tid_in_fifo_queue_at(l, start, tid),
    !tid_returned_ready_before(l, start, tid),
  ensures
    (exists |i: int| start <= i < end && is_poll_task_for_id_at(l, i, tid))
      || (tid_in_fifo_queue_at(l, end, tid) && !tid_returned_ready_before(l, end, tid)),
  decreases end - start,
{
  if start < end && !is_poll_task_for_id_at(l, start, tid) {
    tid_preserved_in_queue_step(l, tid, start, c);
    not_finished_extends(l, tid, start, start + 1);
    tid_survives_or_polled_in_range(l, tid, start + 1, end, c);
  }
}

// === Many events ===

pub open spec fn count_looks_first(l: Log, start: int, end: int) -> nat
  decreases (if end > start { end - start } else { 0 }) as nat,
{
  if start >= end {
    0
  } else {
    count_looks_first(l, start, end - 1) + if is_look_first_at(l, end - 1) { 1nat } else { 0 }
  }
}

/// Without a poll of tid, the polls are at most the entries before it, and one for each look
/// first.
proof fn polls_bounded_by_position(l: Log, tid: TID, start: int, end: int, pos: int, c: Numbers) -> (now: int)
  requires
    executor_inv(l, c),
    0 <= start <= end <= l.len(),
    0 <= pos < fifo_queue_at(l, start).len(),
    fifo_queue_at(l, start)[pos] == tid,
    !tid_returned_ready_before(l, start, tid),
    forall |i: int| start <= i < end ==> !#[trigger] is_poll_task_for_id_at(l, i, tid),
  ensures
    0 <= now < fifo_queue_at(l, end).len(),
    fifo_queue_at(l, end)[now] == tid,
    now + count_poll_tasks_in_range(l, start, end) <= pos + count_looks_first(l, start, end),
  decreases end - start,
{
  if start == end {
    pos
  } else {
    let before = polls_bounded_by_position(l, tid, start, end - 1, pos, c);
    not_finished_extends(l, tid, start, end - 1);
    polls_split(l, start, end - 1, end);
    assert(count_poll_tasks_in_range(l, end, end) == 0);
    position_after_step(l, tid, end - 1, before, c)
  }
}

/// `every` polls lie between two looks first. `last` is the last one, if there is one.
proof fn looks_first_need_polls(l: Log, start: int, end: int, c: Numbers) -> (last: int)
  requires
    executor_inv(l, c),
    0 <= start <= end <= l.len(),
  ensures
    count_looks_first(l, start, end) > 0 ==> {
      &&& start <= last < end
      &&& is_look_first_at(l, last)
      &&& (count_looks_first(l, start, end) - 1) * c.every
        <= count_poll_tasks_in_range(l, start, last)
    },
  decreases end - start,
{
  if start == end {
    start
  } else {
    let before = looks_first_need_polls(l, start, end - 1, c);
    if is_look_first_at(l, end - 1) {
      if count_looks_first(l, start, end - 1) > 0 {
        let rule = looks_first_rarely(c.every);
        assert((rule.acceptance)(l, end - 1));
        assert((rule.validity)(l, end - 1));
        assert(count_poll_tasks_in_range(l, before, end - 1) >= c.every);
        polls_split(l, start, before, end - 1);
        let n = count_looks_first(l, start, end - 1);
        assert(n * c.every == (n - 1) * c.every + c.every) by (nonlinear_arith);
      } else {
        assert(0 * c.every == 0) by (nonlinear_arith);
      }
      end - 1
    } else {
      before
    }
  }
}

proof fn local_wait_is_enough(polls: nat, looks: nat, pos: nat, b: nat, every: nat)
  requires
    every >= 2,
    pos < b,
    polls <= pos + looks,
    looks > 0 ==> (looks - 1) * every <= polls,
  ensures
    polls < local_wait(b, every),
{
  if looks > 0 {
    let e = (every - 1) as nat;
    let m = (looks - 1) as nat;
    // m * every <= polls <= pos + m + 1, so m * e <= pos + 1 <= b.
    assert(m * every == m * e + m) by (nonlinear_arith) requires every == e + 1;
    assert(m <= b / e) by (nonlinear_arith) requires m * e <= b, e >= 1;
  }
}

/// A tick polls something if a task that has not finished is in line.
proof fn one_step_yields_one_poll_task_if_runnable(l_a: Log, l_b: Log, c: Numbers)
  requires
    executor_progress(l_a, l_b, c),
    has_live_entry(l_b, l_a.len() as int),
  ensures
    count_poll_tasks_in_range(l_b, l_a.len() as int, l_b.len() as int) >= 1,
{
  let start = l_a.len() as int;
  let rule = tick_polls_if_runnable();
  assert(is_tick_begin_at(l_b, start));
  assert((rule.acceptance)(l_b, start));
  let j: int = choose |j: int| #![trigger (rule.fulfillment)(l_b, start, j)]
    j > start && (rule.fulfillment)(l_b, start, j) && (rule.timely)(l_b, start, j);
  assert(is_poll_task_at(l_b, j));
  polls_include(l_b, start, l_b.len() as int, j);
}

pub proof fn progress_yields_polled_or_count(l_a: Log, l_b: Log, tid: TID, n: nat, c: Numbers)
  requires
    executor_inv(l_a, c),
    progress_n(executor_module_spec(c).progress, l_a, l_b, n),
    tid_in_fifo_queue_at(l_a, l_a.len() as int, tid),
    !tid_returned_ready_before(l_a, l_a.len() as int, tid),
  ensures
    has_poll_task_for_id_after(l_b, tid, l_a.len() as int)
      || count_poll_tasks_in_range(l_b, l_a.len() as int, l_b.len() as int) >= n,
  decreases n,
{
  if n > 0 {
    let a = l_a.len() as int;
    let l_mid = progress_n_decompose(l_a, l_b, n, c);
    let m = l_mid.len() as int;
    progress_n_implies_prefix(l_mid, l_b, (n - 1) as nat, c);
    fifo_queue_prefix_preserved(l_a, l_mid, a);
    returned_ready_prefix(l_a, l_mid, a, tid);
    assert(tid_in_fifo_queue_at(l_mid, a, tid));
    tid_survives_or_polled_in_range(l_mid, tid, a, m, c);
    if exists |i: int| a <= i < m && is_poll_task_for_id_at(l_mid, i, tid) {
      let i: int = choose |i: int| a <= i < m && is_poll_task_for_id_at(l_mid, i, tid);
      assert(l_mid[i] == l_b[i]);
      assert(is_poll_task_for_id_at(l_b, i, tid));
    } else {
      let q = fifo_queue_at(l_mid, a);
      let k = choose |k: int| 0 <= k < q.len() && #[trigger] q[k] == tid;
      assert(!tid_returned_ready_before(l_mid, a, q[k]));
      one_step_yields_one_poll_task_if_runnable(l_a, l_mid, c);
      progress_yields_polled_or_count(l_mid, l_b, tid, (n - 1) as nat, c);
      if has_poll_task_for_id_after(l_b, tid, m) {
        let i: int = choose |i: int| #![trigger l_b[i]]
          m <= i < l_b.len() && is_poll_task_for_id_at(l_b, i, tid);
        assert(l_b[i] == l_b[i] && a <= i);
      } else {
        polls_prefix_eq(l_mid, l_b, a, m);
        polls_split(l_b, a, m, l_b.len() as int);
      }
    }
  }
}

/// An unfinished task in the local queue is polled within `local_wait` steps, on any run whose
/// end keeps the local queue within b.
pub proof fn executor_drain_env_response_within(l_a: Log, l_b: Log, tid: TID, b: nat, m: nat, c: Numbers)
  requires
    executor_inv(l_a, c),
    c.every >= 2,
    m >= local_wait(b, c.every),
    progress_n(executor_module_spec(c).progress, l_a, l_b, m),
    tid_in_fifo_queue_at(l_a, l_a.len() as int, tid),
    !tid_returned_ready_before(l_a, l_a.len() as int, tid),
    queue_bound_at(l_b, b),
  ensures
    has_poll_task_for_id_after(l_b, tid, l_a.len() as int),
{
  let a = l_a.len() as int;
  let end = l_b.len() as int;
  progress_yields_polled_or_count(l_a, l_b, tid, m, c);
  if !has_poll_task_for_id_after(l_b, tid, a) {
    progress_n_implies_prefix(l_a, l_b, m, c);
    progress_n_preserves_inv(l_a, l_b, m, c);
    fifo_queue_prefix_preserved(l_a, l_b, a);
    returned_ready_prefix(l_a, l_b, a, tid);
    let q = fifo_queue_at(l_b, a);
    let pos: int = choose |k: int| 0 <= k < q.len() && #[trigger] q[k] == tid;
    assert(q.len() <= b);
    assert forall |i: int| a <= i < end implies !#[trigger] is_poll_task_for_id_at(l_b, i, tid) by {
      assert(l_b[i] == l_b[i]);
    }
    let now = polls_bounded_by_position(l_b, tid, a, end, pos, c);
    let last = looks_first_need_polls(l_b, a, end, c);
    let polls = count_poll_tasks_in_range(l_b, a, end);
    let looks = count_looks_first(l_b, a, end);
    if looks > 0 { polls_split(l_b, a, last, end); }
    local_wait_is_enough(polls, looks, pos as nat, b, c.every);
  }
}

/// The same as a contract, anchored at the state where tid is in line: acceptance = tid is in
/// the local queue and unfinished at anchor's end; fulfillment = tid is polled after it.
pub open spec fn drain_contract(anchor: Log) -> AsyncContract<Log, TID> {
  AsyncContract {
    acceptance: |l: Log, tid: TID|
      l == anchor && tid_in_fifo_queue_at(anchor, anchor.len() as int, tid)
        && !tid_returned_ready_before(anchor, anchor.len() as int, tid),
    fulfillment: |l: Log, tid: TID| has_poll_task_for_id_after(l, tid, anchor.len() as int),
    assumption: |l: Log, tid: TID| true,
  }
}

pub proof fn executor_drain_satisfies_liveness_env(anchor: Log, b: nat, c: Numbers)
  requires
    executor_inv(anchor, c),
    c.every >= 2,
  ensures
    bounded_liveness_env_without_arrival(
      executor_module_spec(c), drain_contract(anchor), |l: Log, tid: TID| queue_bound_at(l, b)),
{
  let env = |l: Log, tid: TID| queue_bound_at(l, b);
  let ac = drain_contract(anchor);
  let ms = executor_module_spec(c);
  assert forall |tid: TID, l: Log| #![trigger env(l, tid)]
    (ms.well_formed)(l) && (ac.acceptance)(l, tid) && env(l, tid)
    implies exists |n: nat| #[trigger] env_response_within_trace(l, tid, ms, ac, env, n) by {
    let n = local_wait(b, c.every);
    assert forall |l2: Log| #[trigger] env_progress_n(ms.progress, anchor, l2, n, env, tid)
      implies (ac.fulfillment)(l2, tid) by {
      env_progress_n_implies_progress_n(ms.progress, anchor, l2, n, env, tid);
      env_progress_n_gives_env_at_end(ms.progress, anchor, l2, n, env, tid);
      executor_drain_env_response_within(anchor, l2, tid, b, n, c);
    }
    assert(env_response_within_trace(l, tid, ms, ac, env, n));
  }
}

}
