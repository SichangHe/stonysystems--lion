use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use crate::executor::{executor_module_spec, executor_progress};
#[cfg(verus_keep_ghost)]
use crate::executor::invariants::executor_inv;
#[cfg(verus_keep_ghost)]
use crate::executor::invariants::fifo_task_selection::*;
#[cfg(verus_keep_ghost)]
use crate::executor::invariants::tick_has_all_turns::*;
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

// The wait in the queue: a task with k others before it is polled within `local_wait` ticks.

verus! {

/// Every tick polls the first `per_tick` tasks in line, and all others join behind. Thieves take only from the front.
pub open spec fn local_wait(k: nat, per_tick: nat) -> nat {
  if per_tick >= 1 { k / per_tick + 1 } else { 0 }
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
pub proof fn last_pending_not_finished(l: Log, tid: TID, per_tick: nat)
  requires
    executor_inv(l, per_tick),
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
pub proof fn poll_ok_from_inv(l: Log, i: int, per_tick: nat)
  requires
    executor_inv(l, per_tick),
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
  assert(queue_after[queue_after.len() - 1] == tid);
}

/// The two rules on what leaves the queue: polls and thieves take the first.
pub open spec fn queue_rules(l: Log) -> bool {
  &&& forall |i: int| #[trigger] is_poll_task_at(l, i) ==> poll_ok_at(l, i, get_poll_task_id(l[i]), get_poll_consumed(l[i]))
  &&& forall |i: int| #[trigger] is_stolen_at(l, i) ==> stolen_were_first(l, i)
}

pub proof fn queue_rules_from_inv(l: Log, per_tick: nat)
  requires
    executor_inv(l, per_tick),
  ensures
    queue_rules(l),
{
  assert forall |i: int| #[trigger] is_poll_task_at(l, i) implies
    poll_ok_at(l, i, get_poll_task_id(l[i]), get_poll_consumed(l[i])) by { poll_ok_from_inv(l, i, per_tick); }
  assert forall |i: int| #[trigger] is_stolen_at(l, i) implies stolen_were_first(l, i) by {
    let rule = thieves_take_the_first();
    assert((rule.acceptance)(l, i));
    assert((rule.validity)(l, i));
  }
}

/// How far an event moves back each task that waits. A poll and a thief move it forward, so the number is negative then. If this
/// worker stole some tasks, all but the first go before it.
pub open spec fn moves_back(e: ExecutorEvent) -> int {
  match e {
    ExecutorEvent::Outbound(OutboundCall::PollTask { consumed, .. }) => -(consumed as int),
    ExecutorEvent::Queue(QueueEvent::StolenBy { ids, .. }) => -(ids.len() as int),
    ExecutorEvent::Queue(QueueEvent::StolenFrom { ids, .. }) => drop_n(ids, 1).len() as int,
    _ => 0,
  }
}

/// Where an event moves the entry at `pos`.
pub proof fn place_after_event(l: Log, tid: TID, i: int, pos: int)
  requires
    queue_rules(l),
    0 <= i < l.len(),
    0 <= pos < fifo_queue_at(l, i).len(),
    fifo_queue_at(l, i)[pos] == tid,
    !tid_returned_ready_before(l, i, tid),
    !is_poll_task_for_id_at(l, i, tid),
    !loses(l[i], tid),
  ensures
    0 <= pos + moves_back(l[i]) < fifo_queue_at(l, i + 1).len(),
    fifo_queue_at(l, i + 1)[pos + moves_back(l[i])] == tid,
{
  let (q, q2) = (fifo_queue_at(l, i), fifo_queue_at(l, i + 1));
  let e = l[i];
  if is_poll_task(e) {
    // The poll uses up tid's entry only if it polls tid, or tid has finished.
    assert(is_poll_task_at(l, i));
    let used = get_poll_consumed(e);
    if used > 0 {
      assert(pos >= used) by {
        if pos < used - 1 { assert(tid_returned_ready_before(l, i, q[pos])); }
      }
    }
    assert(q2[pos - used] == tid);
  } else if let ExecutorEvent::Queue(QueueEvent::StolenBy { ids, .. }) = e {
    assert(is_stolen_at(l, i));
    assert(stolen_were_first(l, i));
    if pos < ids.len() { assert(ids[pos] == tid); }
    assert(q2[pos - ids.len()] == tid);
  } else if let ExecutorEvent::Queue(QueueEvent::StolenFrom { ids, .. }) = e {
    assert(q2[pos + drop_n(ids, 1).len()] == tid);
  } else {
    assert(q2[pos] == tid);
  }
}

/// An unfinished task that waits at start is either polled in [start, end), or waits and is unfinished at end.
pub proof fn tid_survives_or_polled_in_range(l: Log, tid: TID, start: int, end: int)
  requires
    queue_rules(l),
    0 <= start <= end <= l.len(),
    tid_in_fifo_queue_at(l, start, tid),
    !tid_returned_ready_before(l, start, tid),
    never_stolen(l, tid),
  ensures
    (exists |i: int| start <= i < end && is_poll_task_for_id_at(l, i, tid))
      || (tid_in_fifo_queue_at(l, end, tid) && !tid_returned_ready_before(l, end, tid)),
  decreases end - start,
{
  if start < end && !is_poll_task_for_id_at(l, start, tid) {
    let q = fifo_queue_at(l, start);
    let k: int = choose |k: int| 0 <= k < q.len() && q[k] == tid;
    assert(!loses(l[start], tid));
    place_after_event(l, tid, start, k);
    not_finished_extends(l, tid, start, start + 1);
    tid_survives_or_polled_in_range(l, tid, start + 1, end);
  }
}

/// While a task waits that was there when a tick began, the worker finds its queue not empty, so it steals nothing.
pub proof fn no_theft_while_it_waits(l: Log, tid: TID, start: int, i: int, per_tick: nat)
  requires
    executor_inv(l, per_tick),
    is_tick_begin_at(l, start),
    start <= i < l.len(),
    tid_in_fifo_queue_at(l, start, tid),
    !tid_returned_ready_before(l, start, tid),
    never_stolen(l, tid),
    forall |j: int| start <= j < i ==> !#[trigger] is_poll_task_for_id_at(l, j, tid),
  ensures
    !is_theft_at(l, i),
{
  if is_theft_at(l, i) {
    let rule = steals_when_empty();
    assert((rule.acceptance)(l, i));
    assert((rule.validity)(l, i));
    let p = choose |p: int| 0 <= p < i && #[trigger] is_found_empty_at(l, p) && no_tick_begin_between(l, p, i);
    assert(p >= start);
    let empty = finds_what_waits();
    assert((empty.acceptance)(l, p));
    assert((empty.validity)(l, p));
    queue_rules_from_inv(l, per_tick);
    tid_survives_or_polled_in_range(l, tid, start, p);
  }
}

// === Many events ===

/// Only the poll of a task that was just stolen uses up no entry, and while tid waits there is none.
pub proof fn a_poll_uses_an_entry(l: Log, tid: TID, start: int, i: int, per_tick: nat)
  requires
    executor_inv(l, per_tick),
    is_tick_begin_at(l, start),
    start <= i < l.len(),
    is_poll_task_at(l, i),
    tid_in_fifo_queue_at(l, start, tid),
    !tid_returned_ready_before(l, start, tid),
    never_stolen(l, tid),
    forall |j: int| start <= j < i ==> !#[trigger] is_poll_task_for_id_at(l, j, tid),
  ensures
    get_poll_consumed(l[i]) >= 1,
{
  poll_ok_from_inv(l, i, per_tick);
  if get_poll_consumed(l[i]) == 0 {
    assert(i > start);
    no_theft_while_it_waits(l, tid, start, i - 1, per_tick);
    assert(is_theft_at(l, i - 1));
  }
}

/// Without a poll of tid, the polls are at most the entries before it. If thieves take some of these, it is less.
proof fn polls_bounded_by_position(l: Log, tid: TID, start: int, end: int, pos: int, per_tick: nat) -> (now: int)
  requires
    executor_inv(l, per_tick),
    0 <= start <= end <= l.len(),
    0 <= pos < fifo_queue_at(l, start).len(),
    fifo_queue_at(l, start)[pos] == tid,
    !tid_returned_ready_before(l, start, tid),
    forall |i: int| start <= i < end ==> !#[trigger] is_poll_task_for_id_at(l, i, tid),
    never_stolen(l, tid),
    start < end ==> is_tick_begin_at(l, start),
  ensures
    0 <= now < fifo_queue_at(l, end).len(),
    fifo_queue_at(l, end)[now] == tid,
    now + count_poll_tasks_in_range(l, start, end) <= pos,
  decreases end - start,
{
  if start == end {
    pos
  } else {
    let i = end - 1;
    let before = polls_bounded_by_position(l, tid, start, i, pos, per_tick);
    not_finished_extends(l, tid, start, i);
    polls_split(l, start, i, end);
    assert(count_poll_tasks_in_range(l, end, end) == 0);
    queue_rules_from_inv(l, per_tick);
    assert(!loses(l[i], tid));
    place_after_event(l, tid, i, before);
    no_theft_while_it_waits(l, tid, start, i, per_tick);
    if is_poll_task_at(l, i) { a_poll_uses_an_entry(l, tid, start, i, per_tick); }
    before + moves_back(l[i])
  }
}

/// While a task waits, the worker does not find the queue empty, so a tick has all its polls.
pub proof fn step_has_all_polls(l_a: Log, l_b: Log, tid: TID, per_tick: nat)
  requires
    executor_progress(l_a, l_b, per_tick),
    tid_in_fifo_queue_at(l_b, l_a.len() as int, tid),
    !tid_returned_ready_before(l_b, l_a.len() as int, tid),
    never_stolen(l_b, tid),
  ensures
    has_poll_task_for_id_after(l_b, tid, l_a.len() as int)
      || count_poll_tasks_in_range(l_b, l_a.len() as int, l_b.len() as int) >= per_tick,
{
  let start = l_a.len() as int;
  let end = l_b.len() - 1;
  let rule = tick_has_all_turns(per_tick);
  assert(is_tick_end_at(l_b, end));
  assert((rule.acceptance)(l_b, end));
  assert((rule.validity)(l_b, end));
  tick_begins_with_step(l_a, l_b, per_tick, end);
  if finds_empty_between(l_b, start, end) {
    let p = choose |p: int| start <= p < end && #[trigger] is_found_empty_at(l_b, p);
    let empty = finds_what_waits();
    assert((empty.acceptance)(l_b, p));
    assert((empty.validity)(l_b, p));
    queue_rules_from_inv(l_b, per_tick);
    tid_survives_or_polled_in_range(l_b, tid, start, p);
    if exists |i: int| start <= i < p && is_poll_task_for_id_at(l_b, i, tid) {
      let i = choose |i: int| start <= i < p && is_poll_task_for_id_at(l_b, i, tid);
      assert(l_b[i] == l_b[i]);
    }
  } else {
    polls_split(l_b, start, end, end + 1);
  }
}

proof fn steps_have_all_polls(l_a: Log, l_b: Log, tid: TID, n: nat, per_tick: nat)
  requires
    executor_inv(l_a, per_tick),
    progress_n(executor_module_spec(per_tick).progress, l_a, l_b, n),
    tid_in_fifo_queue_at(l_a, l_a.len() as int, tid),
    !tid_returned_ready_before(l_a, l_a.len() as int, tid),
    never_stolen(l_b, tid),
  ensures
    has_poll_task_for_id_after(l_b, tid, l_a.len() as int)
      || count_poll_tasks_in_range(l_b, l_a.len() as int, l_b.len() as int) >= n * per_tick,
  decreases n,
{
  if n == 0 {
    assert(0 * per_tick == 0) by (nonlinear_arith);
  } else {
    let a = l_a.len() as int;
    let rest = (n - 1) as nat;
    let l_mid = progress_n_decompose(l_a, l_b, n, per_tick);
    let m = l_mid.len() as int;
    progress_n_implies_prefix(l_mid, l_b, rest, per_tick);
    fifo_queue_prefix_preserved(l_a, l_mid, a);
    returned_ready_prefix(l_a, l_mid, a, tid);
    assert(tid_in_fifo_queue_at(l_mid, a, tid));
    assert forall |i: int| 0 <= i < m implies !#[trigger] loses(l_mid[i], tid) by {
      assert(l_mid[i] == l_b[i]);
      assert(!loses(l_b[i], tid));
    }
    step_has_all_polls(l_a, l_mid, tid, per_tick);
    if has_poll_task_for_id_after(l_mid, tid, a) {
      let i = choose |i: int| #![trigger l_mid[i]] a <= i < m && is_poll_task_for_id_at(l_mid, i, tid);
      assert(l_mid[i] == l_b[i]);
    } else {
      queue_rules_from_inv(l_mid, per_tick);
      tid_survives_or_polled_in_range(l_mid, tid, a, m);
      if exists |i: int| a <= i < m && is_poll_task_for_id_at(l_mid, i, tid) {
        let i = choose |i: int| a <= i < m && is_poll_task_for_id_at(l_mid, i, tid);
        assert(l_mid[i] == l_mid[i]);
      }
      steps_have_all_polls(l_mid, l_b, tid, rest, per_tick);
      if has_poll_task_for_id_after(l_b, tid, m) {
        let i = choose |i: int| #![trigger l_b[i]] m <= i < l_b.len() && is_poll_task_for_id_at(l_b, i, tid);
        assert(l_b[i] == l_b[i] && a <= i);
      } else {
        polls_prefix_eq(l_mid, l_b, a, m);
        polls_split(l_b, a, m, l_b.len() as int);
        assert(n * per_tick == rest * per_tick + per_tick) by (nonlinear_arith)
          requires n == rest + 1;
      }
    }
  }
}

/// Whatever n steps add begins with a tick.
proof fn a_tick_begins(l_a: Log, l_b: Log, n: nat, per_tick: nat)
  requires
    progress_n(executor_module_spec(per_tick).progress, l_a, l_b, n),
    l_a.len() < l_b.len(),
  ensures
    is_tick_begin_at(l_b, l_a.len() as int),
{
  if n == 0 {
    progress_n_zero(l_a, l_b, per_tick);
  } else {
    let mid = progress_n_decompose(l_a, l_b, n, per_tick);
    progress_n_implies_prefix(mid, l_b, (n - 1) as nat, per_tick);
    assert(is_tick_begin_at(mid, l_a.len() as int));
    assert(mid[l_a.len() as int] == l_b[l_a.len() as int]);
  }
}

/// An unfinished task with at most k others before it is polled within `local_wait` steps,
/// whatever joins meanwhile, and whatever others are stolen.
pub proof fn waiting_task_is_polled(l_a: Log, l_b: Log, tid: TID, pos: nat, k: nat, n: nat, per_tick: nat)
  requires
    executor_inv(l_a, per_tick),
    per_tick >= 1,
    n >= local_wait(k, per_tick),
    progress_n(executor_module_spec(per_tick).progress, l_a, l_b, n),
    pos <= k,
    pos < fifo_queue_at(l_a, l_a.len() as int).len(),
    fifo_queue_at(l_a, l_a.len() as int)[pos as int] == tid,
    !tid_returned_ready_before(l_a, l_a.len() as int, tid),
    never_stolen(l_b, tid),
  ensures
    has_poll_task_for_id_after(l_b, tid, l_a.len() as int),
{
  let a = l_a.len() as int;
  let end = l_b.len() as int;
  steps_have_all_polls(l_a, l_b, tid, n, per_tick);
  if !has_poll_task_for_id_after(l_b, tid, a) {
    progress_n_implies_prefix(l_a, l_b, n, per_tick);
    progress_n_preserves_inv(l_a, l_b, n, per_tick);
    fifo_queue_prefix_preserved(l_a, l_b, a);
    returned_ready_prefix(l_a, l_b, a, tid);
    assert forall |i: int| a <= i < end implies !#[trigger] is_poll_task_for_id_at(l_b, i, tid) by {
      assert(l_b[i] == l_b[i]);
    }
    if a < end { a_tick_begins(l_a, l_b, n, per_tick); }
    let now = polls_bounded_by_position(l_b, tid, a, end, pos as int, per_tick);
    assert(n * per_tick > k) by (nonlinear_arith)
      requires n >= k / per_tick + 1, per_tick >= 1;
  }
}

/// The same as a contract, anchored at the state where tid is in line: acceptance = tid is in
/// the queue and unfinished at anchor's end; fulfillment = tid is polled after it.
pub open spec fn drain_contract(anchor: Log) -> AsyncContract<Log, TID> {
  AsyncContract {
    acceptance: |l: Log, tid: TID|
      l == anchor && tid_in_fifo_queue_at(anchor, anchor.len() as int, tid)
        && !tid_returned_ready_before(anchor, anchor.len() as int, tid),
    fulfillment: |l: Log, tid: TID| has_poll_task_for_id_after(l, tid, anchor.len() as int),
    assumption: |l: Log, tid: TID| true,
  }
}

pub proof fn executor_drain_satisfies_liveness_env(anchor: Log, b: nat, per_tick: nat)
  requires
    executor_inv(anchor, per_tick),
    per_tick >= 1,
  ensures
    bounded_liveness_env_without_arrival(
      executor_module_spec(per_tick), drain_contract(anchor), |l: Log, tid: TID| queue_bound_at(l, b) && never_stolen(l, tid)),
{
  let env = |l: Log, tid: TID| queue_bound_at(l, b) && never_stolen(l, tid);
  let ac = drain_contract(anchor);
  let ms = executor_module_spec(per_tick);
  assert forall |tid: TID, l: Log| #![trigger env(l, tid)]
    (ms.well_formed)(l) && (ac.acceptance)(l, tid) && env(l, tid)
    implies exists |n: nat| #[trigger] env_response_within_trace(l, tid, ms, ac, env, n) by {
    let n = local_wait(b, per_tick);
    assert forall |l2: Log| #[trigger] env_progress_n(ms.progress, anchor, l2, n, env, tid)
      implies (ac.fulfillment)(l2, tid) by {
      env_progress_n_implies_progress_n(ms.progress, anchor, l2, n, env, tid);
      env_progress_n_gives_env_at_end(ms.progress, anchor, l2, n, env, tid);
      if n > 0 {
        progress_n_implies_prefix(anchor, l2, n, per_tick);
        fifo_queue_prefix_preserved(anchor, l2, anchor.len() as int);
        let q = fifo_queue_at(anchor, anchor.len() as int);
        assert(fifo_queue_at(l2, anchor.len() as int).len() <= b);
        let pos = choose |k: int| 0 <= k < q.len() && #[trigger] q[k] == tid;
        waiting_task_is_polled(anchor, l2, tid, pos as nat, b, n, per_tick);
      }
    }
    assert(env_response_within_trace(l, tid, ms, ac, env, n));
  }
}

}
