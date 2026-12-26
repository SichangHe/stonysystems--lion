use vstd::prelude::*;
use crate::composed::proof::{many_ticks::*, queue_wait::*, reactor_wakes::*};
use crate::composed::spec::runtime::*;
use crate::composed::spec::theorem::*;
use crate::composed::spec::types::TaskId;
use crate::composed::spec::wakes::*;
use crate::executor::proof::{local_wait::last_poll_idx_properties, progress::*};
use crate::executor::spec::log::{Log as ExecutorLog, *};

// PART 2 OF THE PROOF: a task whose poll ended pending is back in the queue in time.
//
// Four things can bring it back: a timer, a socket, its own yield, or another task or thread. For the first two the reactor
// calls its waker in time (`reactor_wakes`). A yield calls it at once. In these three cases the statement assumes that a
// called waker puts the task into the queue within one tick. For the fourth it assumes that somebody wakes the task in time.
//
// Lines like `assert(l[i] == l[i])` say nothing new. They only point the solver to entry i of the log.

verus! {

/// w has polled the task since s.
pub open spec fn polled_since(s: RuntimeState, s2: RuntimeState, w: WorkerId, tid: TaskId) -> bool {
  has_poll_task_for_id_after(s2.workers[w].worker, tid, s.workers[w].worker.len() as int)
}

/// What it says: while the task is not polled, its last poll stays the last one. Why: the log only grows, and nothing that is
/// new in it is a poll of this task.
pub proof fn last_poll_stays(l: ExecutorLog, l2: ExecutorLog, tid: TaskId)
  requires
    l.is_prefix_of(l2),
    has_poll_for_id(l, tid),
    !has_poll_task_for_id_after(l2, tid, l.len() as int),
  ensures
    0 <= last_poll_idx_for_id(l, tid) < l.len(),
    last_poll_idx_for_id(l2, tid) == last_poll_idx_for_id(l, tid),
    last_poll_is_pending(l2, tid) == last_poll_is_pending(l, tid),
{
  last_poll_idx_properties(l, tid);
  let i = last_poll_idx_for_id(l, tid);
  assert(l2[i] == l[i]);
  assert(has_poll_for_id(l2, tid));
  last_poll_idx_properties(l2, tid);
  let j = last_poll_idx_for_id(l2, tid);
  assert(l2[j] == l2[j]);
  if j < i { assert(!is_poll_task_for_id_at(l2, i, tid)); }
  if i < j { assert(j < l.len()); assert(l[j] == l2[j]); assert(!is_poll_task_for_id_at(l, j, tid)); }
}

/// What it says: if the task is not polled during n ticks, then these are n rounds of the reactor in which the task does
/// nothing. Why: a task does something only when it is polled, and each tick has one round.
proof fn ticks_without_poll_are_rounds(s: RuntimeState, s2: RuntimeState, w: WorkerId, tid: TaskId, n: nat)
  requires
    state_ok(s, w, tid),
    ticks(s, s2, w, tid, n),
    s.workers[w].tasks.contains_key(tid),
    !polled_since(s, s2, w, tid),
  ensures
    rounds_without(s.view(w), s2.view(w), tid, n),
    s2.workers[w].tasks.contains_key(tid) && s2.workers[w].tasks[tid] == s.workers[w].tasks[tid],
  decreases n,
{
  if n > 0 {
    let before = (n - 1) as nat;
    let mid = cut_ticks(s, s2, w, tid, before, 1);
    let end = choose |end: RuntimeState| #[trigger] good_tick(mid, end, w, tid) && ticks(end, s2, w, tid, 0);
    assert(end == s2);
    ticks_keep_all(s, mid, w, tid, before);
    ticks_keep_all(mid, s2, w, tid, 1);
    if polled_since(s, mid, w, tid) {
      polled_stays_polled(mid.workers[w].worker, s2.workers[w].worker, tid, s.workers[w].worker.len() as int);
    }
    ticks_without_poll_are_rounds(s, mid, w, tid, before);
    tick_without_poll_is_a_round(mid, s2, w, tid);
    assert(round_without(mid.view(w), s2.view(w), tid));
  }
}

/// What it says: if the task waits for a timer or a socket, or has yielded, then its waker was called after so many ticks.
/// Why: n ticks are n rounds of the reactor, and `waker_is_called_in_time` says the rest.
proof fn its_waker_was_called(s: RuntimeState, s2: RuntimeState, w: WorkerId, tid: TaskId, n: nat)
  requires
    state_ok(s, w, tid),
    ticks(s, s2, w, tid, n),
    last_poll_is_pending(s.workers[w].worker, tid),
    !waits_only_for_task_wake(s.workers[w].tasks[tid]),
    !polled_since(s, s2, w, tid),
    n >= s.limits.max_timer_rounds && n >= s.limits.max_io_rounds,
  ensures
    waker_was_called(s2.view(w), tid),
{
  hide(crate::reactor::invariants::reactor_inv);
  hide(crate::executor::invariants::executor_inv);
  hide(good_tick);
  ticks_keep_all(s, s2, w, tid, n);
  ticks_without_poll_are_rounds(s, s2, w, tid, n);
  last_poll_stays(s.workers[w].worker, s2.workers[w].worker, tid);
  waker_is_called_in_time(s.view(w), s2.view(w), tid, n);
}

/// What it says: if the task waits only for another task or thread, then it is in the queue after `max_wake_ticks`.
/// Why: the statement assumes this. It counts from the last poll, so we only check that these ticks came after it.
proof fn somebody_woke_it(s: RuntimeState, s2: RuntimeState, w: WorkerId, tid: TaskId, n: nat)
  requires
    state_ok(s, w, tid),
    ticks(s, s2, w, tid, n),
    last_poll_is_pending(s.workers[w].worker, tid),
    waits_only_for_task_wake(s.workers[w].tasks[tid]),
    !polled_since(s, s2, w, tid),
    n >= s.limits.max_wake_ticks,
  ensures
    waiting(s2.workers[w]).contains(tid),
{
  let (l, l2) = (s.workers[w].worker, s2.workers[w].worker);
  ticks_keep_all(s, s2, w, tid, n);
  ticks_without_poll_are_rounds(s, s2, w, tid, n);
  last_poll_stays(l, l2, tid);
  count_tick_ends_additivity_range(l2, last_poll_idx_for_id(l2, tid), l.len() as int, l2.len() as int);
}

/// The longest wait for what the task waits for.
pub open spec fn wait_for_a_wake(limits: Limits) -> nat {
  limits.max_timer_rounds + limits.max_io_rounds + limits.max_wake_ticks
}

/// What it says: the last poll of the task ended pending. After `wait_for_a_wake` ticks (at s2) or one tick later (at s3) it
/// is in the queue, if it was not polled before. Why: either its waker was called until s2, and then it joins within
/// one tick, or somebody else has woken it.
pub proof fn pending_task_is_back_in_the_queue(
  s: RuntimeState, s2: RuntimeState, s3: RuntimeState, w: WorkerId, tid: TaskId, n: nat,
)
  requires
    state_ok(s, w, tid),
    ticks(s, s2, w, tid, n),
    good_tick(s2, s3, w, tid),
    n >= wait_for_a_wake(s.limits),
    last_poll_is_pending(s.workers[w].worker, tid),
  ensures
    polled_since(s, s3, w, tid) || waiting(s2.workers[w]).contains(tid) || waiting(s3.workers[w]).contains(tid),
{
  if !polled_since(s, s3, w, tid) {
    let from = s.workers[w].worker.len() as int;
    ticks_keep_all(s, s2, w, tid, n);
    assert(worker_logs_grow(s2.workers[w], s3.workers[w]));
    if polled_since(s, s2, w, tid) { polled_stays_polled(s2.workers[w].worker, s3.workers[w].worker, tid, from); }
    if waits_only_for_task_wake(s.workers[w].tasks[tid]) {
      somebody_woke_it(s, s2, w, tid, n);
    } else {
      its_waker_was_called(s, s2, w, tid, n);
      if polled_since(s2, s3, w, tid) {
        let l = s3.workers[w].worker;
        let i = choose |i: int| #![trigger l[i]] s2.workers[w].worker.len() <= i < l.len() && is_poll_task_for_id_at(l, i, tid);
        assert(from <= i && l[i] == l[i]);
      }
    }
  }
}

}
