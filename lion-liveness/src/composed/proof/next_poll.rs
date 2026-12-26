use vstd::prelude::*;
use crate::composed::proof::{back_in_the_queue::*, many_ticks::*, queue_place::*, queue_wait::*};
use crate::composed::spec::runtime::*;
use crate::composed::spec::theorem::*;
use crate::composed::spec::types::TaskId;
use crate::executor::invariants::valid_task_polling::tid_returned_ready_before;
use crate::executor::proof::local_wait::*;
use crate::executor::spec::log::*;

// PART 3 OF THE PROOF: the first poll comes in time, and after each poll that ended pending, so does the next one.
//
// The first is only a wait in the queue. The next one is part 2, until the task is in the queue again, and then the
// wait in the queue.
//
// Lines like `assert(l[i] == l[i])` say nothing new. They only point the solver to entry i of the log.

verus! {

/// What it says: a task with k others before it is polled within `ticks_to_first_poll`. Why: every tick polls the first
/// `per_tick` tasks in line, and all others join behind. The first tick is for the worker to see the task.
pub proof fn first_poll_comes_in_time(s: RuntimeState, s2: RuntimeState, w: Wid, tid: TaskId, k: nat)
  requires
    state_ok(s, w, tid),
    has_arrived(s, w, tid, k),
    ticks(s, s2, w, tid, ticks_to_first_poll(s.limits, k)),
  ensures
    polled_since(s, s2, w, tid),
{
  let rest = local_wait(k, s.limits.per_tick);
  let mid = first_tick(s, s2, w, tid, 1 + rest);
  tick_is_a_queue_tick(s, mid, w, tid);
  ticks_keep_all(s, mid, w, tid, 1);
  ticks_are_queue_ticks(mid, s2, w, tid, rest);
  let (l, m, l2) = (s.workers[w], mid.workers[w], s2.workers[w]);
  ticks_are_progress(m, l2, s.limits, rest);
  waiting_task_is_polled_in_time(l, m, l2.worker, s.limits.per_tick, tid, k, rest);
}

/// What it says: a task that is somewhere in the queue at `mid`, and was not polled between s and mid, is polled within
/// `queue_wait`. Why: `queued_task_is_polled`. It asks for a task that has not finished, and without a poll it cannot.
proof fn queued_since_then_polled(s: RuntimeState, mid: RuntimeState, s2: RuntimeState, w: Wid, tid: TaskId, n: nat)
  requires
    state_ok(mid, w, tid),
    ticks(mid, s2, w, tid, n),
    s.workers[w].worker.is_prefix_of(mid.workers[w].worker),
    !tid_returned_ready_before(s.workers[w].worker, s.workers[w].worker.len() as int, tid),
    waiting(mid.workers[w]).contains(tid),
    n >= queue_wait(mid.limits),
  ensures
    polled_since(s, s2, w, tid),
{
  let (l, m, l2) = (s.workers[w].worker, mid.workers[w].worker, s2.workers[w].worker);
  ticks_keep_all(mid, s2, w, tid, n);
  if polled_since(s, mid, w, tid) {
    polled_stays_polled(m, l2, tid, l.len() as int);
  } else {
    unpolled_is_unfinished(l, m, tid);
    ticks_are_queue_ticks(mid, s2, w, tid, n);
    queued_task_is_polled(mid.workers[w], s2.workers[w], mid.limits, tid, n);
    let i = choose |i: int| #![trigger l2[i]] m.len() <= i < l2.len() && is_poll_task_for_id_at(l2, i, tid);
    assert(l.len() <= i && l2[i] == l2[i]);
  }
}

/// The first of n ticks, and the rest.
proof fn first_tick(s: RuntimeState, s2: RuntimeState, w: Wid, tid: TaskId, n: nat) -> (next: RuntimeState)
  requires
    n >= 1,
    ticks(s, s2, w, tid, n),
  ensures
    good_tick(s, next, w, tid),
    ticks(s, next, w, tid, 1),
    ticks(next, s2, w, tid, (n - 1) as nat),
{
  let next = choose |next: RuntimeState| #[trigger] good_tick(s, next, w, tid) && ticks(next, s2, w, tid, (n - 1) as nat);
  assert(ticks(next, next, w, tid, 0));
  next
}

proof fn pending_task_is_unfinished(s: RuntimeState, w: Wid, tid: TaskId)
  requires
    state_ok(s, w, tid),
    last_poll_is_pending(s.workers[w].worker, tid),
  ensures
    !tid_returned_ready_before(s.workers[w].worker, s.workers[w].worker.len() as int, tid),
{
  last_pending_not_finished(s.workers[w].worker, tid, s.limits.per_tick);
}

/// What it says: after a poll that ended pending, the next one comes within `ticks_between_polls`. Why: part 2 puts the task
/// back into the queue, and then it is polled after the wait there.
pub proof fn next_poll_comes_in_time(s: RuntimeState, s2: RuntimeState, w: Wid, tid: TaskId)
  requires
    state_ok(s, w, tid),
    last_poll_is_pending(s.workers[w].worker, tid),
    ticks(s, s2, w, tid, ticks_between_polls(s.limits)),
  ensures
    polled_since(s, s2, w, tid),
{
  hide(state_ok);
  hide(good_tick);
  hide(ticks);
  let a = wait_for_a_wake(s.limits);
  let b = (ticks_between_polls(s.limits) - a) as nat;
  let b2 = (b - 1) as nat;
  // At `woken` its waker was called. At `joined`, one tick later, it is in the queue, if not before.
  let woken = cut_ticks(s, s2, w, tid, a, b);
  let joined = first_tick(woken, s2, w, tid, b);
  ticks_keep_all(s, woken, w, tid, a);
  ticks_keep_all(woken, joined, w, tid, 1);
  ticks_keep_all(joined, s2, w, tid, b2);
  pending_task_is_back_in_the_queue(s, woken, joined, w, tid, a);
  pending_task_is_unfinished(s, w, tid);
  if polled_since(s, joined, w, tid) {
    polled_stays_polled(joined.workers[w].worker, s2.workers[w].worker, tid, s.workers[w].worker.len() as int);
  } else if waiting(woken.workers[w]).contains(tid) {
    queued_since_then_polled(s, woken, s2, w, tid, b);
  } else {
    queued_since_then_polled(s, joined, s2, w, tid, b2);
  }
}

}
