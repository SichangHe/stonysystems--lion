use vstd::prelude::*;
use crate::composed::spec::alignment::*;
use crate::composed::spec::assumptions::*;
use crate::composed::spec::runtime::{RuntimeState, WorkerId};
use crate::composed::spec::state::*;
use crate::composed::spec::theorem::{one_tick_of, task_logs_fit, worker_logs_grow};
use crate::composed::spec::types::TaskId;
use crate::composed::spec::wakes::*;
use crate::executor::spec::log::{has_poll_task_for_id_after, last_poll_is_pending};
use crate::framework::{action_safety::action_safety_satisfied, local_liveness::local_liveness_satisfied};
use crate::reactor::contracts::bounded_io_wakeup::*;
use crate::reactor::invariants::{reactor_inv, wake_on_io_ready::*};
use crate::reactor::proof::io_liveness::*;
use crate::reactor::proof::round_extension::*;
use crate::reactor::proof::timer_liveness::timer_wakes;
use crate::reactor::reactor_progress;
use crate::reactor::spec::{events as re, log as rl, types::ResourceIdView};
use crate::utilities::invariants::wakeup_guarantee::*;
use crate::utilities::spec::log as ul;

// A task that waits for a timer or a socket: the reactor calls its waker in time. Nothing is asked of other tasks and futures
// that use the same reactor, but that they leave alone what our task waits for. The lemmas hold wherever the called waker
// sends the task.
//
// Lines like `assert(l[i] == l[i])` say nothing new. They only point the solver to entry i of the log.

verus! {

// === Rounds of the reactor ===

/// What it says: each round looks at the clock and asks for events at least once, whatever place we count from.
/// Why: the rules of the reactor's log say it for one round, and counts add up.
pub proof fn a_round_counts(l: rl::Log, l2: rl::Log, start: int)
  requires
    reactor_inv(l),
    reactor_progress(l, l2),
    0 <= start <= l.len(),
  ensures
    count_get_current_time_in_range(l2, start, l2.len() as int)
      >= count_get_current_time_in_range(l, start, l.len() as int) + 1,
    count_poll_events_in_range(l2, start, l2.len() as int)
      >= count_poll_events_in_range(l, start, l.len() as int) + 1,
{
  let (mid, end) = (l.len() as int, l2.len() as int);
  one_round_has_at_least_one_timestamp(l, l2);
  one_round_has_at_least_one_poll_events(l, l2);
  count_split_additive(l2, start, mid, end);
  count_on_prefix_eq(l, l2, start, mid);
  count_poll_events_split_additive(l2, start, mid, end);
  count_poll_events_on_prefix_eq(l, l2, start, mid);
}

/// One round of the reactor in which tid is not polled. Others do as they like.
pub open spec fn round_without(s: WorkerView, s2: WorkerView, tid: TaskId) -> bool {
  &&& reactor_inv(s2.reactor_log)
  &&& reactor_progress(s.reactor_log, s2.reactor_log)
  &&& s.task_logs.contains_key(tid) && s2.task_logs.contains_key(tid) && s2.task_logs[tid] == s.task_logs[tid]
  &&& events_grow(s.events, s2.events)
}

pub open spec fn rounds_without(s: WorkerView, s2: WorkerView, tid: TaskId, n: nat) -> bool
  decreases n,
{
  if n == 0 {
    s2 == s
  } else {
    exists |mid: WorkerView| rounds_without(s, mid, tid, (n - 1) as nat) && #[trigger] round_without(mid, s2, tid)
  }
}

/// What it says: a tick of the theorem in which tid is not polled is such a round. Why: a task's log grows only when
/// the task is polled.
pub proof fn tick_without_poll_is_a_round(s: RuntimeState, s2: RuntimeState, w: WorkerId, tid: TaskId)
  requires
    s.has_worker(w),
    one_tick_of(s, s2, w, tid),
    s.workers[w].tasks.contains_key(tid),
    !has_poll_task_for_id_after(s2.workers[w].worker, tid, s.workers[w].worker.len() as int),
  ensures
    round_without(s.view(w), s2.view(w), tid),
{
  let (l, l2) = (s.workers[w], s2.workers[w]);
  assert(worker_logs_grow(s.workers[w], s2.workers[w]));
  assert(l2.tasks.contains_key(tid) && is_task_log_prefix(l.tasks[tid], l2.tasks[tid]));
  assert(l2.tasks[tid] =~= l.tasks[tid]);
}

/// What it says: n rounds later, the reactor has looked at the clock and asked for events n times since any place in its
/// log before. Why: round by round.
pub proof fn rounds_count(s: WorkerView, s2: WorkerView, tid: TaskId, n: nat)
  requires
    reactor_inv(s.reactor_log),
    rounds_without(s, s2, tid, n),
  ensures
    reactor_inv(s2.reactor_log),
    s.task_logs.contains_key(tid) ==> s2.task_logs.contains_key(tid) && s2.task_logs[tid] == s.task_logs[tid],
    events_grow(s.events, s2.events),
    rl::is_prefix_of(s.reactor_log, s2.reactor_log),
    forall |start: int| 0 <= start <= s.reactor_log.len()
      ==> #[trigger] count_get_current_time_in_range(s2.reactor_log, start, s2.reactor_log.len() as int) >= n,
    forall |start: int| 0 <= start <= s.reactor_log.len()
      ==> #[trigger] count_poll_events_in_range(s2.reactor_log, start, s2.reactor_log.len() as int) >= n,
  decreases n,
{
  if n > 0 {
    let mid = choose |mid: WorkerView| rounds_without(s, mid, tid, (n - 1) as nat) && #[trigger] round_without(mid, s2, tid);
    rounds_count(s, mid, tid, (n - 1) as nat);
    let (l, l2) = (mid.reactor_log, s2.reactor_log);
    assert forall |start: int| 0 <= start <= s.reactor_log.len()
      implies #[trigger] count_get_current_time_in_range(l2, start, l2.len() as int) >= n by {
      a_round_counts(l, l2, start);
    }
    assert forall |start: int| 0 <= start <= s.reactor_log.len()
      implies #[trigger] count_poll_events_in_range(l2, start, l2.len() as int) >= n by {
      a_round_counts(l, l2, start);
    }
  }
}

// === The waker is called ===

/// What it says: the reactor registered a timer at r. Nobody took it away, and the reactor looked at the clock often enough. So
/// it called the waker. Why: one of these looks showed the deadline, and then the reactor calls the waker in the same round.
pub proof fn timer_fires(l: rl::Log, r: int, n: nat)
  requires
    reactor_inv(l),
    0 <= r < l.len() && rl::is_succ_register_timer_at(l, r),
    crate::reactor::invariants::wake_on_expired::timer_not_deregistered_through(l, r, l.len() as int),
    crate::reactor::proof::timer_liveness::deadline_comes_within(l, r, n),
    count_get_current_time_in_range(l, r, l.len() as int) >= n,
  ensures
    timer_waker_called(l, r),
{
  timer_wakes(l, r, n);
}

/// What it says: the latest waker of this direction at `before` is the one that was set at r. Maybe it was set again since then.
/// Why: go back through the log. The first waker that we meet is this one, since nobody set a different one (`waker_stays`).
proof fn latest_waker_is(l: rl::Log, r: int, reading: bool, before: int) -> (at: int)
  requires
    0 <= r < before <= l.len(),
    rl::is_succ_set_waker_at(l, r) && is_for(l[r], reading),
    waker_stays(l, r, reading),
  ensures
    r <= at < before && rl::is_succ_set_waker_at(l, at) && is_for(l[at], reading),
    re::get_set_waker_rid(l[at]) == re::get_set_waker_rid(l[r]),
    re::get_set_waker_waker(l[at]) == re::get_set_waker_waker(l[r]),
    reading ==> find_last_set_waker_for_rid_readable_rec(l, re::get_set_waker_rid(l[r]), before) == at,
    !reading ==> find_last_set_waker_for_rid_writable_rec(l, re::get_set_waker_rid(l[r]), before) == at,
  decreases before,
{
  let last = before - 1;
  assert(l[last] == l[last]);
  if last == r || rl::is_succ_set_waker_at(l, last) && re::get_set_waker_rid(l[last]) == re::get_set_waker_rid(l[r])
    && is_for(l[last], reading) {
    last
  } else {
    latest_waker_is(l, r, reading, last)
  }
}

/// What it says: the reactor got a waker for a socket at r. It stayed, and the socket got ready. So the reactor called this waker,
/// and not that of a task that waits for the other direction. Why: the reactor calls the latest waker of the direction that got
/// ready, and that is ours.
#[verifier::rlimit(50)]
pub proof fn socket_wakes(l: rl::Log, r: int, reading: bool)
  requires
    reactor_inv(l),
    rl::is_succ_set_waker_at(l, r) && is_for(l[r], reading),
    waker_stays(l, r, reading),
    got_ready_since(l, r, reading),
  ensures
    socket_waker_called(l, r),
{
  let rid = re::get_set_waker_rid(l[r]);
  let i = choose |i: int| #![trigger l[i]] r < i < l.len() && rl::is_io_event_ready_at(l, i)
    && re::get_io_event(l[i]).resource_id == rid
    && if reading { re::get_io_event(l[i]).readable } else { re::get_io_event(l[i]).writable };
  let a = crate::reactor::invariants::set_waker_active_io::set_waker_active_io();
  assert(action_safety_satisfied(a, l));
  let at = latest_waker_is(l, r, reading, i);
  assert((a.acceptance)(l, at));
  assert((a.validity)(l, at));
  assert(rl::io_syscall_active_at_set_waker(l, rid, at));
  assert forall |k: int| at < k < i implies !(rl::io_syscall_deregistered_at(l, k)
    && re::get_io_syscall_deregister_rid(l[k]) == rid) by { assert(l[k] == l[k]); }
  if reading {
    let p = wake_on_io_ready_readable();
    assert(local_liveness_satisfied(p, l));
    assert(has_valid_set_waker_readable_syscall(l, i));
    assert((p.acceptance)(l, i));
    let w = choose |w: int| #![trigger (p.fulfillment)(l, i, w)] w > i && (p.fulfillment)(l, i, w) && (p.timely)(l, i, w);
    assert(response_fn_readable(l, i, w));
    assert(l[w] == l[w]);
  } else {
    let p = wake_on_io_ready_writable();
    assert(local_liveness_satisfied(p, l));
    assert(has_valid_set_waker_writable_syscall(l, i));
    assert((p.acceptance)(l, i));
    let w = choose |w: int| #![trigger (p.fulfillment)(l, i, w)] w > i && (p.fulfillment)(l, i, w) && (p.timely)(l, i, w);
    assert(response_fn_writable(l, i, w));
    assert(l[w] == l[w]);
  }
}

/// What it says: the last poll of tid ended pending, and tid waits for a timer or a socket, or it has yielded, maybe among other
/// things. Then its waker was called after so many rounds without a poll.
///
/// Why: a poll that ends pending has asked for a wake (`utilities_inv`). There are three cases.
///   It yielded: that counts as a call of its waker at once.
///   A timer: its time comes within `max_timer_rounds` rounds, and nobody drops it (`timers_behave`). So `timer_fires`.
///   A socket: it gets ready within `max_io_rounds` rounds, and the waker stays (`sockets_behave`). So `socket_wakes`.
/// For the last two, `waits_have_events` gives the place r in the reactor's log where the wait began.
pub proof fn waker_is_called_in_time(start: WorkerView, s: WorkerView, tid: TaskId, n: nat)
  requires
    reactor_inv(start.reactor_log),
    rounds_without(start, s, tid, n),
    start.task_logs.contains_key(tid),
    waits_have_events(start, tid),
    task_log_ends_with_pending(start.task_logs[tid]),
    utilities_inv(start.task_logs[tid]),
    !waits_only_for_task_wake(start.task_logs[tid]),
    last_poll_is_pending(s.executor_log, tid),
    timers_behave(s, tid) && sockets_behave(s, tid),
    n >= s.limits.max_timer_rounds && n >= s.limits.max_io_rounds,
  ensures
    waker_was_called(s, tid),
{
  let log = start.task_logs[tid];
  let last = log.len() - 1;
  let l = s.reactor_log;
  rounds_count(start, s, tid, n);
  let g = wakeup_guarantee();
  assert((g.acceptance)(log, last));
  assert((g.validity)(log, last));
  if ul::has_defer_in_current_poll(log, last) {
  } else if ul::has_active_timer_with_waker(log, last) {
    let t = choose |t: int| #[trigger] ul::waits_for_timer(log, t, last);
    let r = start.events[(tid, t)];
    assert(waits_since(log, t));
    assert(s.events[(tid, t)] == r && l[r] == start.reactor_log[r]);
    if !timer_waker_called(l, r) {
      assert(ul::waits_for_timer(s.task_logs[tid], t, last));
      timer_fires(l, r, s.limits.max_timer_rounds);
    }
  } else {
    let (t, reading) = choose |t: int, reading: bool| #[trigger] ul::waits_for_socket(log, t, reading, last);
    let r = start.events[(tid, t)];
    assert(waits_since(log, t));
    assert(s.events[(tid, t)] == r && l[r] == start.reactor_log[r]);
    if !socket_waker_called(l, r) {
      assert(ul::waits_for_socket(s.task_logs[tid], t, reading, last));
      assert(count_poll_events_in_range(l, r, l.len() as int) >= n);
      socket_wakes(l, r, reading);
    }
  }
}

}
