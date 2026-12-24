use vstd::prelude::*;
use crate::composed::proof::reactor_wakes::{socket_wakes, timer_fires};
use crate::composed::spec::alignment::{is_event_of, waits_since};
use crate::composed::spec::types::TaskId;
use crate::composed::spec::wakes::{socket_waker_called, timer_waker_called, waits_only_for_task_wake};
use crate::stealing::proof::run_facts::*;
use crate::stealing::spec::{assumptions::*, state::*, steps::*};
use crate::utilities::invariants::wakeup_guarantee::*;
use crate::utilities::spec::log as task_log;

// PART 5 OF THE PROOF: a task whose last poll ended pending is woken in time, by a timer, a socket, its own yield, or somebody else.
//
// Timers and sockets may belong to the reactor of any worker, as every worker goes on with its ticks.

verus! {

/// The first state from i on in which `d` has passed since i. As time does not jump, exactly d has passed.
proof fn when_it_has_passed(run: Run, i: int, j: int, d: nat) -> (m: int)
  requires
    keeps_the_rules(run),
    0 <= i <= j < run.len(),
    run[j].time >= run[i].time + d,
  ensures
    i <= m <= j,
    run[m].time == run[i].time + d,
  decreases j - i,
{
  if run[j].time == run[i].time + d {
    j
  } else {
    if i < j { let step = step_at(run, j - 1); }
    when_it_has_passed(run, i, j - 1, d)
  }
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

/// The longest time until a wake.
pub open spec fn time_to_wake(limits: Limits) -> nat {
  limits.max_timer_time + limits.max_io_time + limits.max_wake_time + 2 * limits.max_tick_time
}

/// tid waits for a timer (`reading` is none) or a socket since operation t.
spec fn waits_for(l: task_log::Log, t: int, reading: Option<bool>) -> bool {
  match reading {
    None => task_log::waits_for_timer(l, t, l.len() - 1),
    Some(r) => task_log::waits_for_socket(l, t, r, l.len() - 1),
  }
}

/// What it says: tid is idle from i to j, and waits for a timer or socket that comes within d. Then less than d and two ticks have passed.
/// Why: after d the reactor of worker w has seen it. By the end of its tick it has called the waker, and that puts tid into a queue within
/// one more.
proof fn a_reactor_wakes_it(run: Run, tid: TaskId, i: int, j: int, t: int, reading: Option<bool>, d: nat)
  requires
    keeps_the_rules(run),
    environment_ok(run, tid),
    is_idle_from(run, tid, i, j),
    waits_for(run[i].tasks[tid], t, reading),
    d == if reading is None { run[0].limits.max_timer_time } else { run[0].limits.max_io_time },
  ensures
    run[j].time < run[i].time + d + 2 * run[0].limits.max_tick_time,
{
  let tick = run[0].limits.max_tick_time;
  if run[j].time >= run[i].time + d + 2 * tick {
    let log = run[i].tasks[tid];
    assert(is_idle(run[i], tid));
    assert(polls_are_limited(run[i], tid) && task_log_fits(run[i], tid));
    assert(waits_since(log, t));
    let (w, r) = run[i].events[(tid, t)];
    what_stays(run, 0, i);
    assert(run[0].has_worker(w));
    let m = when_it_has_passed(run, i, j, d);
    let begin = next_begin(run, w, m, j);
    let k = begin - 1;
    at_a_begin(run, w, begin);
    rules_at(run, w, k);
    what_stays(run, m, k);
    what_stays(run, k, begin);
    let l = run[k].workers[w].reactor;
    what_the_reactor_keeps(run, w, i, k, (tid, t));
    assert(l[r] == run[i].workers[w].reactor[r]);
    assert(is_idle_from(run, tid, i, k));
    assert(is_idle_from(run, tid, k, j));
    assert(run[k].tasks[tid] == log);
    let last = log.len() - 1;
    match reading {
      None => {
        assert(task_log::waits_for_timer(run[i].tasks[tid], t, last));
        if !timer_waker_called(l, r) { timer_fires(l, r, 0); }
        assert(task_log::waits_for_timer(run[k].tasks[tid], t, last));
      },
      Some(rd) => {
        assert(task_log::waits_for_socket(run[i].tasks[tid], t, rd, last));
        if !socket_waker_called(l, r) { socket_wakes(l, r, rd); }
        assert(task_log::waits_for_socket(run[k].tasks[tid], t, rd, last));
      },
    }
    assert(waker_was_called(run[k], tid));
  }
}

/// What it says: tid is not idle for longer than `time_to_wake`. Why: a poll that ends pending has asked for a wake (`utilities_inv`), and
/// each kind comes in time.
proof fn not_idle_for_long(run: Run, tid: TaskId, i: int, j: int)
  requires
    keeps_the_rules(run),
    environment_ok(run, tid),
    is_idle_from(run, tid, i, j),
  ensures
    run[j].time < run[i].time + time_to_wake(run[0].limits),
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
  } else if task_log::has_active_timer_with_waker(log, last) {
    let t = choose |t: int| #[trigger] task_log::waits_for_timer(log, t, last);
    a_reactor_wakes_it(run, tid, i, j, t, None, run[0].limits.max_timer_time);
  } else if task_log::has_active_io_with_waker(log, last) {
    let (t, reading) = choose |t: int, reading: bool| #[trigger] task_log::waits_for_socket(log, t, reading, last);
    a_reactor_wakes_it(run, tid, i, j, t, Some(reading), run[0].limits.max_io_time);
  } else {
    assert(waits_only_for_task_wake(log));
  }
}

/// What it says: an idle task is somewhere in the runtime again within `time_to_wake`. Why: else it would be idle for longer.
pub proof fn it_is_woken(run: Run, tid: TaskId, i: int, end: int) -> (k: int)
  requires
    keeps_the_rules(run),
    environment_ok(run, tid),
    0 <= i <= end < run.len(),
    is_idle(run[i], tid),
    !is_finished(run[end], tid),
    run[end].time >= run[i].time + time_to_wake(run[0].limits),
  ensures
    i <= k <= end,
    is_somewhere(run[k], tid),
    run[k].time <= run[i].time + time_to_wake(run[0].limits),
{
  assert(is_idle_from(run, tid, i, i));
  first_awake(run, tid, i, i, end)
}

/// The same, once it was idle until j.
proof fn first_awake(run: Run, tid: TaskId, i: int, j: int, end: int) -> (k: int)
  requires
    keeps_the_rules(run),
    environment_ok(run, tid),
    j <= end < run.len(),
    is_idle_from(run, tid, i, j),
    !is_finished(run[end], tid),
    run[end].time >= run[i].time + time_to_wake(run[0].limits),
  ensures
    i <= k <= end,
    is_somewhere(run[k], tid),
    run[k].time <= run[i].time + time_to_wake(run[0].limits),
  decreases end - j,
{
  hide(environment_ok);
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
