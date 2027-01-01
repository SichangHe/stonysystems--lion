use vstd::prelude::*;
use crate::composed::proof::reactor_wakes::{socket_wakes, timer_fires};
use crate::composed::spec::alignment::{is_event_of, waits_since};
use crate::composed::spec::assumptions::{got_ready_since, waker_stays};
use crate::composed::spec::types::TaskId;
use crate::composed::spec::wakes::{socket_waker_called, timer_waker_called, waits_only_for_task_wake};
use crate::reactor::invariants::{reactor_inv, wake_on_expired::timer_not_deregistered_through};
use crate::reactor::spec::log::Log as ReactorLog;
use crate::stealing::proof::{one_step::*, run_facts::*};
use crate::stealing::spec::{assumptions::*, state::*, steps::*};
use crate::utilities::invariants::wakeup_guarantee::*;
use crate::utilities::spec::log as task_log;

// PART 5 OF THE PROOF: a task whose last poll ended pending is woken after a limited number of ticks, by a timer, a socket, its own yield, or somebody else.
//
// An idle task is not stolen, so its owner stays, and with it the reactor at which it waits.

verus! {

/// What it says: a step leaves an idle task to its owner. Why: a thief takes only what waits in a queue.
proof fn no_step_steals_an_idle_task(s: RuntimeState, s2: RuntimeState, step: Step, tid: TaskId, w: WorkerId)
  requires
    does(s, s2, step),
    s.has_worker(w),
    is_idle(s, tid),
    owns(s.workers[w], tid),
  ensures
    owns(s2.workers[w], tid),
{
  hide(owns);
  who_owns_it(s, s2, step, tid, w);
  if let Step::Steals { thief, victim, n } = step {
    let q = waiting(s.workers[victim]);
    let ids = q.take(n as int);
    if ids.contains(tid) {
      assert(q[ids.index_of(tid)] == tid);
      assert(may_be_stolen(s.workers[victim], tid));
      assert(owns(s.workers[victim], tid)) by { reveal(owns); }
      assert(s.has_worker(victim) && has_task(s.workers[victim], tid));
    }
  }
}

/// What it says: while tid is idle, its owner stays. Why: step by step.
pub proof fn its_owner_stays(run: Run, tid: TaskId, w: WorkerId, i: int, j: int)
  requires
    keeps_the_rules(run),
    is_idle_from(run, tid, i, j),
    run[0].has_worker(w),
    owns(run[i].workers[w], tid),
  ensures
    owns(run[j].workers[w], tid),
  decreases j - i,
{
  hide(owns);
  hide(does);
  hide(is_idle);
  if i < j {
    assert(is_idle_from(run, tid, i, j - 1));
    its_owner_stays(run, tid, w, i, j - 1);
    what_stays(run, 0, j - 1);
    assert(run[j - 1].has_worker(w));
    let step = step_at(run, j - 1);
    no_step_steals_an_idle_task(run[j - 1], run[j], step, tid, w);
  }
}

/// The step in which the owner begins its tick number n since state i.
proof fn when_it_began(run: Run, tid: TaskId, i: int, j: int, n: nat) -> (k: int)
  requires
    0 <= i <= j < run.len(),
    n >= 1,
    after_ticks(run, tid, i, j, n),
  ensures
    i < k <= j,
    owner_begins(run, tid, k),
    ticks_of_task(run, tid, k - 1) == ticks_of_task(run, tid, i) + n - 1,
  decreases j - i,
{
  if i < j && after_ticks(run, tid, i, j - 1, n) { when_it_began(run, tid, i, j - 1, n) } else { j }
}

proof fn what_the_reactor_keeps(run: Run, w: WorkerId, i: int, j: int, key: (TaskId, int))
  requires
    keeps_the_rules(run),
    0 <= i <= j < run.len(),
    run[0].has_worker(w),
  ensures
    run[i].workers[w].reactor.is_prefix_of(run[j].workers[w].reactor),
    run[i].events.contains_key(key) ==> run[j].events.contains_key(key) && run[j].events[key] == run[i].events[key],
  decreases j - i,
{
  if i < j {
    what_the_reactor_keeps(run, w, i, j - 1, key);
    let step = step_at(run, j - 1);
    what_stays(run, 0, j - 1);
    assert(run[j - 1].has_worker(w));
  }
}

/// The most ticks of the owner until a wake.
pub open spec fn ticks_to_wake(limits: Limits) -> nat {
  limits.max_timer_ticks + limits.max_io_ticks + limits.max_wake_ticks + 1
}

/// tid waits for a timer (`reading` is none) or a socket since operation t.
spec fn waits_for(l: task_log::Log, t: int, reading: Option<bool>) -> bool {
  match reading {
    None => task_log::waits_for_timer(l, t, l.len() - 1),
    Some(r) => task_log::waits_for_socket(l, t, r, l.len() - 1),
  }
}

/// The reactor's log shows that the waker for this timer or socket was called.
spec fn was_called(l: ReactorLog, r: int, reading: Option<bool>) -> bool {
  if reading is None { timer_waker_called(l, r) } else { socket_waker_called(l, r) }
}

/// The reactor saw that the time has come, or heard that the socket is ready. And nobody took the timer away, or replaced the waker.
spec fn has_come(l: ReactorLog, r: int, reading: Option<bool>) -> bool {
  match reading {
    None => saw_its_time(l, r) && timer_not_deregistered_through(l, r, l.len() as int),
    Some(rd) => got_ready_since(l, r, rd) && waker_stays(l, r, rd),
  }
}

/// What it says: between two ticks, a reactor has called the waker for all that has come. Why: the lemmas on one reactor say so.
proof fn it_calls_the_waker(l: ReactorLog, r: int, reading: Option<bool>, log: task_log::Log, t: int)
  requires
    reactor_inv(l),
    0 <= r < l.len(),
    waits_for(log, t, reading),
    is_event_of(l[r], log[t]),
    has_come(l, r, reading),
  ensures
    was_called(l, r, reading),
{
  hide(reactor_inv);
  match reading {
    None => { timer_fires(l, r, 0); },
    Some(rd) => { socket_wakes(l, r, rd); },
  }
}

/// What it says: tid waits for a timer or socket that comes within d ticks. Then it is not idle any more after d + 1 ticks.
/// Why: when the owner begins tick d + 1, it is between two ticks, and its reactor has seen it. So it has called the waker, and that puts
/// tid into the queue before the owner begins this tick.
proof fn a_reactor_wakes_it(run: Run, tid: TaskId, i: int, j: int, t: int, reading: Option<bool>, d: nat)
  requires
    keeps_the_rules(run),
    environment_ok(run, tid),
    has_one_owner(run[0], tid),
    is_idle_from(run, tid, i, j),
    waits_for(run[i].tasks[tid], t, reading),
    is_at_owner(run[i], tid, t),
    d == if reading is None { run[0].limits.max_timer_ticks } else { run[0].limits.max_io_ticks },
  ensures
    !after_ticks(run, tid, i, j, d + 1),
{
  hide(reactor_inv);
  hide(one_step);
  hide(is_idle);
  hide(timer_waker_called);
  hide(socket_waker_called);
  hide(got_ready_since);
  hide(waker_stays);
  hide(timer_not_deregistered_through);
  hide(saw_its_time);
  if after_ticks(run, tid, i, j, d + 1) {
    let log = run[i].tasks[tid];
    let last = log.len() - 1;
    assert(is_idle(run[i], tid));
    assert(polls_are_limited(run[i], tid) && task_log_fits(run[i], tid));
    assert(waits_since(log, t));
    let (w, r) = run[i].events[(tid, t)];
    what_stays(run, 0, i);
    what_stays(run, 0, j);
    assert(run[0].has_worker(w));
    let begin = when_it_began(run, tid, i, j, d + 1);
    let k = begin - 1;
    assert(is_idle_from(run, tid, i, begin));
    its_owner_stays(run, tid, w, i, begin);
    only_its_ticks_count(run, tid, w, begin);
    at_a_begin(run, w, begin);
    rules_at(run, w, k);
    what_the_reactor_keeps(run, w, i, k, (tid, t));
    let l = run[k].workers[w].reactor;
    assert(l[r] == run[i].workers[w].reactor[r]);
    assert(is_idle_from(run, tid, i, k));
    assert(run[k].tasks[tid] == log);
    its_owner_stays(run, tid, w, i, k);
    what_stays(run, 0, k);
    assert(run[k].has_worker(w) && is_at_owner(run[k], tid, t));
    match reading {
      None => { assert(task_log::waits_for_timer(run[i].tasks[tid], t, last)); },
      Some(rd) => { assert(task_log::waits_for_socket(run[i].tasks[tid], t, rd, last)); },
    }
    if !was_called(l, r, reading) { it_calls_the_waker(l, r, reading, log, t); }
    match reading {
      None => { assert(task_log::waits_for_timer(run[k].tasks[tid], t, last)); },
      Some(rd) => { assert(task_log::waits_for_socket(run[k].tasks[tid], t, rd, last)); },
    }
    assert(waker_was_called(run[k], tid));
    assert(is_idle_from(run, tid, k, j));
  }
}

/// What it says: tid is not idle any more after `ticks_to_wake`. Why: a poll that ends pending has asked for a wake (`utilities_inv`), and
/// each kind comes in time.
proof fn not_idle_for_long(run: Run, tid: TaskId, i: int, j: int)
  requires
    keeps_the_rules(run),
    environment_ok(run, tid),
    has_one_owner(run[0], tid),
    is_idle_from(run, tid, i, j),
  ensures
    !after_ticks(run, tid, i, j, ticks_to_wake(run[0].limits)),
{
  assert(is_idle(run[i], tid));
  assert(polls_are_limited(run[i], tid) && task_log_fits(run[i], tid));
  let log = run[i].tasks[tid];
  let last = log.len() - 1;
  let g = wakeup_guarantee();
  assert((g.acceptance)(log, last));
  assert((g.validity)(log, last));
  if task_log::has_defer_in_current_poll(log, last) {
    assert(waker_was_called(run[i], tid));
  } else if exists |t: int| #[trigger] waits_since(log, t) && is_at_owner(run[i], tid, t) {
    let t = choose |t: int| #[trigger] waits_since(log, t) && is_at_owner(run[i], tid, t);
    if waits_for(log, t, None) {
      a_reactor_wakes_it(run, tid, i, j, t, None, run[0].limits.max_timer_ticks);
    } else {
      let reading = waits_for(log, t, Some(true));
      a_reactor_wakes_it(run, tid, i, j, t, Some(reading), run[0].limits.max_io_ticks);
    }
  } else {
    assert(waits_only_elsewhere(run[i], tid));
  }
}

/// What it says: an idle task is somewhere in the runtime again after at most `ticks_to_wake`. Why: else it would be idle for longer.
pub proof fn it_is_woken(run: Run, tid: TaskId, i: int, end: int) -> (k: int)
  requires
    keeps_the_rules(run),
    environment_ok(run, tid),
    has_one_owner(run[0], tid),
    0 <= i <= end < run.len(),
    is_idle(run[i], tid),
    !is_finished(run[end], tid),
    after_ticks(run, tid, i, end, ticks_to_wake(run[0].limits)),
  ensures
    i <= k <= end,
    is_somewhere(run[k], tid),
    ticks_of_task(run, tid, k) <= ticks_of_task(run, tid, i) + ticks_to_wake(run[0].limits),
{
  assert(is_idle_from(run, tid, i, i));
  first_awake(run, tid, i, i, end)
}

/// The same, once it was idle until j.
proof fn first_awake(run: Run, tid: TaskId, i: int, j: int, end: int) -> (k: int)
  requires
    keeps_the_rules(run),
    environment_ok(run, tid),
    has_one_owner(run[0], tid),
    j <= end < run.len(),
    is_idle_from(run, tid, i, j),
    !is_finished(run[end], tid),
    after_ticks(run, tid, i, end, ticks_to_wake(run[0].limits)),
  ensures
    i <= k <= end,
    is_somewhere(run[k], tid),
    ticks_of_task(run, tid, k) <= ticks_of_task(run, tid, i) + ticks_to_wake(run[0].limits),
  decreases end - j,
{
  hide(environment_ok);
  hide(has_one_owner);
  hide(keeps_the_rules);
  hide(does);
  hide(is_finished);
  hide(is_somewhere);
  hide(was_polled);
  not_idle_for_long(run, tid, i, j);
  let step = step_at(run, j);
  if is_idle(run[j + 1], tid) {
    assert(is_idle_from(run, tid, i, j + 1));
    first_awake(run, tid, i, j + 1, end)
  } else {
    unfinished_before(run, tid, j + 1, end);
    assert(is_idle(run[j], tid));
    still_polled(run, tid, j, j + 1);
    j + 1
  }
}

pub proof fn still_polled(run: Run, tid: TaskId, i: int, j: int)
  requires
    keeps_the_rules(run),
    0 <= i <= j < run.len(),
    was_polled(run[i], tid),
  ensures
    was_polled(run[j], tid),
{
  use crate::executor::spec::log::*;
  let w = choose |w: WorkerId| #[trigger] run[i].has_worker(w) && has_poll_for_id(run[i].workers[w].log, tid);
  what_stays(run, 0, i);
  what_stays(run, i, j);
  logs_only_grow(run, w, i, j);
  let (l, l2) = (log_at(run, w, i), log_at(run, w, j));
  let x = choose |x: int| #![trigger l[x]] 0 <= x < l.len() && is_poll_task_for_id_at(l, x, tid);
  assert(l2[x] == l[x]);
  assert(is_poll_task_for_id_at(l2, x, tid));
  assert(run[j].has_worker(w) && has_poll_for_id(run[j].workers[w].log, tid));
}

}
