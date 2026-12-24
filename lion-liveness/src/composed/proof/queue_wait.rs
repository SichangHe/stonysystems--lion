use vstd::prelude::*;
use crate::composed::proof::queue_place::*;
use crate::composed::spec::runtime::*;
use crate::composed::spec::theorem::*;
use crate::composed::spec::types::TaskId;
use crate::executor::{executor_module_spec, executor_progress};
use crate::executor::invariants::executor_inv;
use crate::executor::invariants::fifo_task_selection::returned_ready_prefix;
use crate::executor::invariants::valid_task_polling::tid_returned_ready_before;
use crate::executor::proof::{local_wait::*, progress::*};
use crate::executor::spec::events::*;
use crate::executor::spec::log::{Log as ExecutorLog, *};
use crate::framework::module_spec::{is_valid_trace, progress_n};

// From the wake of a task to its poll, over many ticks. All lemmas speak of one queue and the worker that polls it, and
// start when the queue's log names the task. So they hold whichever queue a wake chooses.

verus! {

/// What the lemmas need of the worker and its queue, at every state of the run.
pub open spec fn queue_ok(l: WorkerLogs, limits: Limits, tid: TaskId) -> bool {
  &&& executor_inv(l.worker, limits.per_tick)
  &&& copy_is_right(l)
  &&& waiting(l).len() <= limits.max_local_q
  // As `woken_task_joins_in_time`.
  &&& forall |i: int| #[trigger] is_waking_at(l.worker, i, tid) && count_tick_ends_after(l.worker, i) >= limits.max_wake_ticks
        ==> !on_its_way_since(l.queue, copied(l.worker.take(i)).len() as int, tid)
}

pub open spec fn queue_tick(l: WorkerLogs, l2: WorkerLogs, limits: Limits, tid: TaskId) -> bool {
  &&& queue_ok(l2, limits, tid)
  &&& executor_progress(l.worker, l2.worker, limits.per_tick)
  &&& l.queue.is_prefix_of(l2.queue)
  &&& l.queue.is_prefix_of(copied(l2.worker))
}

pub open spec fn queue_ticks(l: WorkerLogs, l2: WorkerLogs, limits: Limits, tid: TaskId, n: nat) -> bool
  decreases n,
{
  if n == 0 {
    l2 == l
  } else {
    exists |mid: WorkerLogs| #[trigger] queue_tick(l, mid, limits, tid) && queue_ticks(mid, l2, limits, tid, (n - 1) as nat)
  }
}

/// A tick of the theorem is such a tick.
pub proof fn tick_is_a_queue_tick(s: RuntimeState, s2: RuntimeState, w: Wid, tid: TaskId)
  requires
    s.has_worker(w),
    one_tick_of(s, s2, w, tid),
    environment_ok(s2, w, tid),
  ensures
    queue_tick(s.workers[w], s2.workers[w], s.limits, tid),
{
  assert(worker_logs_grow(s.workers[w], s2.workers[w]));
}

// === Many ticks ===

/// a + b ticks are a ticks and then b.
pub proof fn split_ticks(l: WorkerLogs, l2: WorkerLogs, limits: Limits, tid: TaskId, a: nat, b: nat) -> (mid: WorkerLogs)
  requires
    queue_ticks(l, l2, limits, tid, a + b),
  ensures
    queue_ticks(l, mid, limits, tid, a),
    queue_ticks(mid, l2, limits, tid, b),
  decreases a,
{
  if a == 0 {
    l
  } else {
    let next = choose |next: WorkerLogs| #[trigger] queue_tick(l, next, limits, tid)
      && queue_ticks(next, l2, limits, tid, (a + b - 1) as nat);
    assert((a + b - 1) as nat == (a - 1) as nat + b);
    split_ticks(next, l2, limits, tid, (a - 1) as nat, b)
  }
}

pub proof fn ticks_grow_logs(l: WorkerLogs, l2: WorkerLogs, limits: Limits, tid: TaskId, n: nat)
  requires
    queue_ok(l, limits, tid),
    queue_ticks(l, l2, limits, tid, n),
  ensures
    queue_ok(l2, limits, tid),
    l.worker.is_prefix_of(l2.worker),
    l.queue.is_prefix_of(l2.queue),
    count_tick_ends_between(l2.worker, l.worker.len() as int, l2.worker.len() as int) >= n,
  decreases n,
{
  if n > 0 {
    let mid = choose |mid: WorkerLogs| #[trigger] queue_tick(l, mid, limits, tid)
      && queue_ticks(mid, l2, limits, tid, (n - 1) as nat);
    ticks_grow_logs(mid, l2, limits, tid, (n - 1) as nat);
    let (a, b, c) = (l.worker.len() as int, mid.worker.len() as int, l2.worker.len() as int);
    single_progress_has_tick_end(l.worker, mid.worker, limits.per_tick);
    count_tick_ends_prefix_equals(mid.worker, l2.worker, a, b);
    count_tick_ends_additivity_range(l2.worker, a, b, c);
    assert(l.worker =~= l2.worker.subrange(0, a));
  }
}

proof fn ticks_are_progress(l: WorkerLogs, l2: WorkerLogs, limits: Limits, tid: TaskId, n: nat)
  requires
    queue_ticks(l, l2, limits, tid, n),
  ensures
    progress_n(executor_module_spec(limits.per_tick).progress, l.worker, l2.worker, n),
  decreases n,
{
  let progress = executor_module_spec(limits.per_tick).progress;
  if n == 0 {
    let trace = seq![l.worker];
    assert(trace.len() == 1 && is_valid_trace(progress, trace));
  } else {
    let mid = choose |mid: WorkerLogs| #[trigger] queue_tick(l, mid, limits, tid)
      && queue_ticks(mid, l2, limits, tid, (n - 1) as nat);
    ticks_are_progress(mid, l2, limits, tid, (n - 1) as nat);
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

proof fn polled_stays_polled(l: ExecutorLog, l2: ExecutorLog, tid: TaskId, from: int)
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

/// Without a poll, a task does not finish.
proof fn unpolled_is_unfinished(l: ExecutorLog, l2: ExecutorLog, tid: TaskId)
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

/// And for one that was woken, but may not be in the queue yet.
pub open spec fn wake_wait(limits: Limits) -> nat {
  1 + limits.max_wake_ticks + queue_wait(limits)
}

/// A task in the queue is polled in time.
pub proof fn queued_task_is_polled(l: WorkerLogs, l2: WorkerLogs, limits: Limits, tid: TaskId, n: nat)
  requires
    limits.per_tick >= 1,
    queue_ok(l, limits, tid),
    queue_ticks(l, l2, limits, tid, n),
    n >= queue_wait(limits),
    waiting(l).contains(tid),
    !tid_returned_ready_before(l.worker, l.worker.len() as int, tid),
  ensures
    has_poll_task_for_id_after(l2.worker, tid, l.worker.len() as int),
{
  let mid = choose |mid: WorkerLogs| #[trigger] queue_tick(l, mid, limits, tid)
    && queue_ticks(mid, l2, limits, tid, (n - 1) as nat);
  let k = choose |k: int| 0 <= k < waiting(l).len() && waiting(l)[k] == tid;
  ticks_are_progress(mid, l2, limits, tid, (n - 1) as nat);
  assert(k / limits.per_tick as int <= limits.max_local_q as int / limits.per_tick as int) by (nonlinear_arith)
    requires k <= limits.max_local_q, limits.per_tick >= 1;
  assert(l.worker.is_prefix_of(mid.worker));
  waiting_task_is_polled_in_time(l, mid, l2.worker, limits.per_tick, tid, k as nat, (n - 1) as nat);
}

/// The queue's log has a `Waking` that the worker copied, so the worker's log names it.
proof fn copy_has_entry(l: ExecutorLog, p: int) -> (i: int)
  requires
    0 <= p < copied(l).len(),
  ensures
    0 <= i < l.len() && is_news(l[i]) && l[i]->Queue_0 == copied(l)[p],
    copied(l.take(i)).len() == p,
  decreases l.len(),
{
  let before = l.drop_last();
  let last = l.len() - 1;
  if p < copied(before).len() {
    let i = copy_has_entry(before, p);
    assert(before.take(i) =~= l.take(i));
    i
  } else {
    assert(l.take(last) =~= before);
    last
  }
}

/// A task whose wake is on its way is in the queue in time, or was polled already.
proof fn wake_arrives(l: WorkerLogs, l2: WorkerLogs, limits: Limits, tid: TaskId, n: nat, p: int)
  requires
    queue_ok(l, limits, tid),
    queue_ticks(l, l2, limits, tid, n),
    n >= 1 + limits.max_wake_ticks,
    on_its_way_since(l.queue, p, tid),
    !tid_returned_ready_before(l.worker, l.worker.len() as int, tid),
  ensures
    waiting(l2).contains(tid) || has_poll_task_for_id_after(l2.worker, tid, l.worker.len() as int),
{
  let mid = choose |mid: WorkerLogs| #[trigger] queue_tick(l, mid, limits, tid)
    && queue_ticks(mid, l2, limits, tid, (n - 1) as nat);
  ticks_grow_logs(l, l2, limits, tid, n);
  ticks_grow_logs(mid, l2, limits, tid, (n - 1) as nat);
  let (start, len) = (l.worker.len() as int, l2.worker.len() as int);
  let i = copy_has_entry(mid.worker, p);
  assert(copied(mid.worker)[p] == l.queue[p]);
  assert(l2.worker[i] == mid.worker[i] && l2.worker.take(i) =~= mid.worker.take(i));
  assert(is_waking_at(l2.worker, i, tid));
  count_tick_ends_additivity_range(l2.worker, i, mid.worker.len() as int, len);
  assert(count_tick_ends_after(l2.worker, i) >= limits.max_wake_ticks);
  assert(!on_its_way_since(l2.queue, p, tid));
  let j = choose |j: int| j > p && #[trigger] joins_woken_at(l2.queue, j, tid);
  assert(j >= l.queue.len()) by {
    if j < l.queue.len() { assert(joins_woken_at(l.queue, j, tid)); }
  }
  assert(l2.worker.take(start) =~= l.worker);
  if !has_poll_task_for_id_after(l2.worker, tid, start) {
    unpolled_is_unfinished(l.worker, l2.worker, tid);
    joined_task_waits_or_was_polled(l2, limits.per_tick, tid, start, j);
  }
}

/// The queue's log names the wake of a task that was not polled since: the task is in the queue, or on its way there. Then
/// the worker of this queue polls it in time.
pub proof fn woken_task_is_polled(l: WorkerLogs, l2: WorkerLogs, limits: Limits, tid: TaskId, n: nat)
  requires
    limits.per_tick >= 1,
    queue_ok(l, limits, tid),
    queue_ticks(l, l2, limits, tid, n),
    n >= wake_wait(limits),
    waiting(l).contains(tid) || exists |p: int| #[trigger] on_its_way_since(l.queue, p, tid),
    !tid_returned_ready_before(l.worker, l.worker.len() as int, tid),
  ensures
    has_poll_task_for_id_after(l2.worker, tid, l.worker.len() as int),
{
  if waiting(l).contains(tid) {
    queued_task_is_polled(l, l2, limits, tid, n);
  } else {
    let p = choose |p: int| #[trigger] on_its_way_since(l.queue, p, tid);
    let a = 1 + limits.max_wake_ticks;
    let b = (n - a) as nat;
    assert(n == a + b);
    let mid = split_ticks(l, l2, limits, tid, a, b);
    let start = l.worker.len() as int;
    ticks_grow_logs(l, mid, limits, tid, a);
    ticks_grow_logs(mid, l2, limits, tid, b);
    wake_arrives(l, mid, limits, tid, a, p);
    if has_poll_task_for_id_after(mid.worker, tid, start) {
      polled_stays_polled(mid.worker, l2.worker, tid, start);
    } else {
      unpolled_is_unfinished(l.worker, mid.worker, tid);
      queued_task_is_polled(mid, l2, limits, tid, b);
      let i = choose |i: int| #![trigger l2.worker[i]]
        mid.worker.len() <= i < l2.worker.len() && is_poll_task_for_id_at(l2.worker, i, tid);
      assert(is_poll_task_for_id_at(l2.worker, i, tid));
    }
  }
}

}
