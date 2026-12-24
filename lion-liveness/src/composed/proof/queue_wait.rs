use vstd::prelude::*;
use crate::composed::proof::queue_place::*;
use crate::composed::spec::runtime::*;
use crate::composed::spec::theorem::*;
use crate::composed::spec::types::TaskId;
use crate::executor::{executor_module_spec, executor_progress};
use crate::executor::invariants::executor_inv;
use crate::executor::invariants::fifo_task_selection::{fifo_queue_at, returned_ready_prefix};
use crate::executor::invariants::valid_task_polling::tid_returned_ready_before;
use crate::executor::proof::{local_wait::*, progress::*};
use crate::executor::spec::events::*;
use crate::executor::spec::log::{Log as ExecutorLog, *};
use crate::framework::module_spec::{is_valid_trace, progress_n};

// From the queue to the poll of a task, over many ticks. All lemmas speak of one queue and the worker that polls it, and
// start when the task is in the queue. So they hold whichever queue a wake chooses.
//
// Lines like `assert(l[i] == l[i])` say nothing new. They only point the solver to entry i of the log.

verus! {

/// What the lemmas need of the worker and its queue, at every state of the run.
pub open spec fn queue_ok(l: WorkerLogs, limits: Limits) -> bool {
  &&& executor_inv(l.worker, limits.per_tick)
  &&& copy_is_right(l)
  &&& news_ok(l)
  &&& no_look_in(l.queue)
  &&& waiting(l).len() <= limits.max_local_q
}

pub open spec fn queue_tick(l: WorkerLogs, l2: WorkerLogs, limits: Limits) -> bool {
  &&& queue_ok(l2, limits)
  &&& executor_progress(l.worker, l2.worker, limits.per_tick)
  &&& l.queue.is_prefix_of(l2.queue)
  &&& l.queue.is_prefix_of(copied(l2.worker))
}

pub open spec fn queue_ticks(l: WorkerLogs, l2: WorkerLogs, limits: Limits, n: nat) -> bool
  decreases n,
{
  if n == 0 {
    l2 == l
  } else {
    exists |mid: WorkerLogs| #[trigger] queue_tick(l, mid, limits) && queue_ticks(mid, l2, limits, (n - 1) as nat)
  }
}

/// What it says: a tick of the theorem is such a tick. Why: it asks for more.
pub proof fn tick_is_a_queue_tick(s: RuntimeState, s2: RuntimeState, w: WorkerId, tid: TaskId)
  requires
    s.has_worker(w),
    one_tick_of(s, s2, w, tid),
    environment_ok(s2, w, tid),
  ensures
    queue_tick(s.workers[w], s2.workers[w], s.limits),
{
  assert(worker_logs_grow(s.workers[w], s2.workers[w]));
}

// === Many ticks ===

/// What it says: a + b ticks are a ticks and then b. Why: count off a of them, one by one.
pub proof fn split_ticks(l: WorkerLogs, l2: WorkerLogs, limits: Limits, a: nat, b: nat) -> (mid: WorkerLogs)
  requires
    queue_ticks(l, l2, limits, a + b),
  ensures
    queue_ticks(l, mid, limits, a),
    queue_ticks(mid, l2, limits, b),
  decreases a,
{
  if a == 0 {
    l
  } else {
    let next = choose |next: WorkerLogs| #[trigger] queue_tick(l, next, limits)
      && queue_ticks(next, l2, limits, (a + b - 1) as nat);
    assert((a + b - 1) as nat == (a - 1) as nat + b);
    split_ticks(next, l2, limits, (a - 1) as nat, b)
  }
}

/// What it says: after n ticks the logs have only grown, the worker's log has n more ends of ticks, and all is still well.
/// Why: tick by tick.
pub proof fn ticks_grow_logs(l: WorkerLogs, l2: WorkerLogs, limits: Limits, n: nat)
  requires
    queue_ok(l, limits),
    queue_ticks(l, l2, limits, n),
  ensures
    queue_ok(l2, limits),
    l.worker.is_prefix_of(l2.worker),
    l.queue.is_prefix_of(l2.queue),
    count_tick_ends_between(l2.worker, l.worker.len() as int, l2.worker.len() as int) >= n,
  decreases n,
{
  if n > 0 {
    let mid = choose |mid: WorkerLogs| #[trigger] queue_tick(l, mid, limits)
      && queue_ticks(mid, l2, limits, (n - 1) as nat);
    ticks_grow_logs(mid, l2, limits, (n - 1) as nat);
    let (a, b, c) = (l.worker.len() as int, mid.worker.len() as int, l2.worker.len() as int);
    single_progress_has_tick_end(l.worker, mid.worker, limits.per_tick);
    count_tick_ends_prefix_equals(mid.worker, l2.worker, a, b);
    count_tick_ends_additivity_range(l2.worker, a, b, c);
    assert(l.worker =~= l2.worker.subrange(0, a));
  }
}

/// What it says: for the worker's own log these are n steps in the words of the framework. Why: put the logs after each tick
/// in a row.
pub proof fn ticks_are_progress(l: WorkerLogs, l2: WorkerLogs, limits: Limits, n: nat)
  requires
    queue_ticks(l, l2, limits, n),
  ensures
    progress_n(executor_module_spec(limits.per_tick).progress, l.worker, l2.worker, n),
  decreases n,
{
  let progress = executor_module_spec(limits.per_tick).progress;
  if n == 0 {
    let trace = seq![l.worker];
    assert(trace.len() == 1 && is_valid_trace(progress, trace));
  } else {
    let mid = choose |mid: WorkerLogs| #[trigger] queue_tick(l, mid, limits)
      && queue_ticks(mid, l2, limits, (n - 1) as nat);
    ticks_are_progress(mid, l2, limits, (n - 1) as nat);
    let rest = choose |t: Seq<ExecutorLog>| #![trigger t.len()]
      t.len() == n && t.first() == mid.worker && t.last() == l2.worker && is_valid_trace(progress, t);
    let trace = seq![l.worker] + rest;
    assert(is_valid_trace(progress, trace)) by {
      assert forall |i: int| 0 <= i < trace.len() - 1 implies progress(#[trigger] trace[i], trace[i + 1]) by {
        if i > 0 { assert(trace[i] == rest[i - 1] && trace[i + 1] == rest[i]); }
      }
    }
    assert(trace.len() == n + 1 && trace.first() == l.worker && trace.last() == l2.worker);
  }
}

/// What it says: a poll stays in the log. Why: the log only grows.
pub proof fn polled_stays_polled(l: ExecutorLog, l2: ExecutorLog, tid: TaskId, from: int)
  requires
    l.is_prefix_of(l2),
    0 <= from,
    has_poll_task_for_id_after(l, tid, from),
  ensures
    has_poll_task_for_id_after(l2, tid, from),
{
  let i = choose |i: int| #![trigger l[i]] from <= i < l.len() && is_poll_task_for_id_at(l, i, tid);
  assert(l2[i] == l[i]);
}

/// What it says: without a poll, a task does not finish. Why: finished means that a poll returned Ready.
pub proof fn unpolled_is_unfinished(l: ExecutorLog, l2: ExecutorLog, tid: TaskId)
  requires
    l.is_prefix_of(l2),
    !tid_returned_ready_before(l, l.len() as int, tid),
    !has_poll_task_for_id_after(l2, tid, l.len() as int),
  ensures
    !tid_returned_ready_before(l2, l2.len() as int, tid),
{
  let start = l.len() as int;
  assert(l =~= l2.subrange(0, start));
  returned_ready_prefix(l, l2, start, tid);
  assert forall |j: int| start <= j < l2.len() implies !#[trigger] is_poll_task_for_id_at(l2, j, tid) by {
    assert(l2[j] == l2[j]);
  }
  not_finished_extends(l2, tid, start, l2.len() as int);
}

// === The wait ===

/// So many ticks at most until the poll, for a task that is anywhere in the queue.
pub open spec fn queue_wait(limits: Limits) -> nat {
  1 + local_wait(limits.max_local_q, limits.per_tick)
}

/// What it says: the worker sees tid in its queue, and fewer are before it than n ticks poll. Then tid is polled within n ticks, if no
/// thief takes it. Why: tick by tick, with `a_tick_moves_it`.
proof fn seen_task_is_polled(l: WorkerLogs, l2: WorkerLogs, limits: Limits, tid: TaskId, p: int, n: nat)
  requires
    queue_ok(l, limits),
    queue_ticks(l, l2, limits, n),
    nobody_steals(l2.queue, tid),
    !tid_returned_ready_before(l.worker, l.worker.len() as int, tid),
    ({
      let q = fifo_queue_at(l.worker, l.worker.len() as int);
      0 <= p < q.len() && q[p] == tid
    }),
    n_ahead(l, p) < n * limits.per_tick,
  ensures
    has_poll_task_for_id_after(l2.worker, tid, l.worker.len() as int),
  decreases n,
{
  hide(executor_inv);
  ticks_grow_logs(l, l2, limits, n);
  stolen_by_nobody_before(l.queue, l2.queue, tid);
  n_ahead_is_its_place(l, limits.per_tick, tid, p);
  if n == 0 {
    assert(0 * limits.per_tick == 0) by (nonlinear_arith);
  } else {
    let rest = (n - 1) as nat;
    let mid = choose |mid: WorkerLogs| #[trigger] queue_tick(l, mid, limits) && queue_ticks(mid, l2, limits, rest);
    ticks_grow_logs(mid, l2, limits, rest);
    stolen_by_nobody_before(mid.queue, l2.queue, tid);
    let p2 = a_tick_moves_it(l, mid, limits.per_tick, tid, p);
    let start = l.worker.len() as int;
    if has_poll_task_for_id_after(mid.worker, tid, start) {
      polled_stays_polled(mid.worker, l2.worker, tid, start);
    } else {
      unpolled_is_unfinished(l.worker, mid.worker, tid);
      assert(n * limits.per_tick == rest * limits.per_tick + limits.per_tick) by (nonlinear_arith) requires n == rest + 1;
      seen_task_is_polled(mid, l2, limits, tid, p2, rest);
      let i = choose |i: int| #![trigger l2.worker[i]] mid.worker.len() <= i < l2.worker.len() && is_poll_task_for_id_at(l2.worker, i, tid);
      assert(start <= i && l2.worker[i] == l2.worker[i]);
    }
  }
}

proof fn stolen_by_nobody_before(q: Seq<QueueEvent>, q2: Seq<QueueEvent>, tid: TaskId)
  requires
    q.is_prefix_of(q2),
    nobody_steals(q2, tid),
  ensures
    nobody_steals(q, tid),
{
  assert forall |i: int| 0 <= i < q.len() implies !loses(ExecutorEvent::Queue(#[trigger] q[i]), tid) by { assert(q[i] == q2[i]); }
}

/// What it says: a task in the queue is polled in time, wherever in the queue it is, if no thief takes it. Why: after one tick the worker sees
/// it. Then at most `max_local_q` others are before it, and each tick polls `per_tick` of them.
pub proof fn queued_task_is_polled(l: WorkerLogs, l2: WorkerLogs, limits: Limits, tid: TaskId, n: nat)
  requires
    limits.per_tick >= 1,
    queue_ok(l, limits),
    queue_ticks(l, l2, limits, n),
    n >= queue_wait(limits),
    waiting(l).contains(tid),
    !tid_returned_ready_before(l.worker, l.worker.len() as int, tid),
    nobody_steals(l2.queue, tid),
  ensures
    has_poll_task_for_id_after(l2.worker, tid, l.worker.len() as int),
{
  hide(executor_inv);
  let rest = (n - 1) as nat;
  let mid = choose |mid: WorkerLogs| #[trigger] queue_tick(l, mid, limits) && queue_ticks(mid, l2, limits, rest);
  let start = l.worker.len() as int;
  ticks_grow_logs(mid, l2, limits, rest);
  stolen_by_nobody_before(mid.queue, l2.queue, tid);
  assert(l.worker.is_prefix_of(mid.worker));
  the_worker_sees_it(l, mid, limits.per_tick, tid);
  if has_poll_task_for_id_after(mid.worker, tid, start) {
    polled_stays_polled(mid.worker, l2.worker, tid, start);
  } else {
    unpolled_is_unfinished(l.worker, mid.worker, tid);
    let q = fifo_queue_at(mid.worker, mid.worker.len() as int);
    let p = choose |p: int| 0 <= p < q.len() && #[trigger] q[p] == tid;
    n_ahead_is_its_place(mid, limits.per_tick, tid, p);
    assert(rest * limits.per_tick > limits.max_local_q) by (nonlinear_arith)
      requires rest >= limits.max_local_q / limits.per_tick + 1, limits.per_tick >= 1;
    seen_task_is_polled(mid, l2, limits, tid, p, rest);
    let i = choose |i: int| #![trigger l2.worker[i]] mid.worker.len() <= i < l2.worker.len() && is_poll_task_for_id_at(l2.worker, i, tid);
    assert(start <= i && l2.worker[i] == l2.worker[i]);
  }
}

}
