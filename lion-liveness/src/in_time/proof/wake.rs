use vstd::prelude::*;
use crate::composed::spec::types::TaskId;
use crate::in_time::proof::next_tick::*;
use crate::in_time::{assumptions::*, code::*, state::*, theorem::*};
use crate::stealing::proof::{run_facts::*, wakes::its_owner_stays};
use crate::stealing::spec::{assumptions::idle_tasks_do_nothing, state::*, steps::*};
use crate::utilities::spec::log as task_log;

// PART 2 OF THE PROOF IN TIME: an idle task is woken soon, whichever worker watches what it waits for.

verus! {

/// What it says: a task that is idle at moment i is not idle any more at some moment within `max_wait_time` and
/// 2 ticks. Why: the source comes, its watcher begins a tick, asks the system in it, and has woken the task before it begins the next one.
pub proof fn is_woken_in_time(run: TimedRun, tid: TaskId, limits: TimeLimits, i: int, end: int) -> (k: int)
  requires
    theorem_applies(run, tid, limits),
    0 <= i <= end < run.len(),
    is_idle(states(run)[i], tid),
    run[end].time >= run[i].time + limits.max_wait_time + 2 * limits.max_tick_time,
  ensures
    i < k <= end,
    !is_idle(states(run)[k], tid),
    run[k].time <= run[i].time + limits.max_wait_time + 2 * limits.max_tick_time,
{
  hide(is_idle);
  hide(keeps_the_rules);
  hide(code_is_right);
  hide(comes_in_time);
  hide(sleeps_are_limited);
  hide(calls_wake);
  let s = states(run);
  let last = first_at(run, i, end, run[i].time + limits.max_wait_time + 2 * limits.max_tick_time);
  what_code_must_do(run, tid, i);
  if forall |k: int| i <= k <= last ==> is_idle(#[trigger] s[k], tid) {
    assert(is_idle_from(s, tid, i, last));
    if yielded(run[i], tid) || was_called_in_last_poll(run, tid, i) {
      its_owner_ticks(run, tid, limits, i, last);
    } else if is_called_after(run, tid, i, limits.max_wait_time) {
      assert(run[last].calls.skip(run[i].calls.len() as int).contains(tid));
      nobody_calls_it(run, tid, i, last);
    } else {
      let t = choose |t: int| #[trigger] comes_in_time(run, tid, i, t, limits.max_wait_time);
      its_source_wakes(run, tid, limits, i, last, t);
    }
    assert(false);
  }
  let k = choose |k: int| i <= k <= last && !is_idle(#[trigger] s[k], tid);
  times_grow(run, k, last);
  k
}

/// While tid is idle, nobody has called its waker.
proof fn nobody_calls_it(run: TimedRun, tid: TaskId, i: int, j: int)
  requires
    calls_wake(run, tid),
    is_idle_from(states(run), tid, i, j),
  ensures
    run[i].calls.is_prefix_of(run[j].calls),
    !run[j].calls.skip(run[i].calls.len() as int).contains(tid),
  decreases j - i,
{
  hide(is_idle);
  if i < j {
    let s = states(run);
    assert(is_idle(s[i], tid));
    nobody_calls_it(run, tid, i, j - 1);
    let (a, b, n) = (run[j - 1].calls, run[j - 1 + 1].calls, run[i].calls.len() as int);
    assert(is_idle(s[j], tid) && s[j] == run[j].state);
    if b != a {
      assert(b =~= a.push(b.last()));
      assert(b.skip(n) =~= a.skip(n).push(b.last()));
      assert(b.last() != tid);
    }
  } else {
    assert(run[j].calls.skip(run[i].calls.len() as int) =~= seq![]);
  }
}

/// Source t comes in time, so the task cannot stay idle until `last`.
proof fn its_source_wakes(run: TimedRun, tid: TaskId, limits: TimeLimits, i: int, last: int, t: int)
  requires
    theorem_applies(run, tid, limits),
    is_idle_from(states(run), tid, i, last),
    comes_in_time(run, tid, i, t, limits.max_wait_time),
    run[last].time >= run[i].time + limits.max_wait_time + 2 * limits.max_tick_time,
  ensures
    false,
{
  hide(is_idle);
  hide(keeps_the_rules);
  hide(system_and_program_behave);
  hide(sleeps_are_limited);
  hide(notes_are_right);
  hide(code_is_right);
  hide(source_came);
  hide(asked_the_system);
  hide(worker_ok);
  hide(task_log::waits_for_timer);
  hide(task_log::waits_for_socket);
  let s = states(run);
  let w = watcher(run[i], tid, t);
  assert(s[i] == run[i].state && s[0] == run[0].state);
  assert(is_idle(s[i], tid));
  what_code_must_do(run, tid, i);
  what_stays(s, 0, i);
  assert(s[0].has_worker(w)) by {
    if waits_for_socket(run[i], tid, t, true) { } else if waits_for_socket(run[i], tid, t, false) { } else { assert(waits_for_timer(run[i], tid, t)); }
  }
  assert(ticks_are_limited(run, limits)) by { reveal(system_and_program_behave); }
  let from = first_at(run, i, last, run[i].time + limits.max_wait_time);
  let m1 = next_begin(run, limits, w, from, last);
  let m2 = next_begin(run, limits, w, m1, last);
  assert(asked_the_system(run, w, m1 - 1, m2 - 1));
  assert(is_idle_from(s, tid, i, m2 - 1));
  at_a_begin(s, w, m2);
  times_grow(run, from, m1 - 1);
  assert(s[m2 - 1] == run[m2 - 1].state);
  assert(is_between_ticks(run[m2 - 1].state.workers[w]));
  assert(source_came(run[m2 - 1], tid, t));
  assert(s[m2 - 1].tasks[tid] == s[i].tasks[tid]);
  assert(watcher(run[m2 - 1], tid, t) == w);
  assert(is_idle_from(s, tid, m2 - 1, m2 - 1 + 1));
  assert(!begins_at(s, w, m2));
}

/// The parts of `code_is_right`, while the rest stays hidden.
proof fn what_code_must_do(run: TimedRun, tid: TaskId, i: int)
  requires
    code_is_right(run, tid),
    0 <= i < run.len(),
  ensures
    keeps_the_rules(states(run)),
    each_tick_asks_the_system(run),
    sources_wake(run, tid),
    calls_wake(run, tid),
    sleeps_are_limited(run),
    logs_fit(run[i], tid),
    idle_tasks_do_nothing(states(run), tid),
{
}

/// A task that yielded, or whose waker was called in its poll: its owner begins a tick, but may not while the task is idle.
proof fn its_owner_ticks(run: TimedRun, tid: TaskId, limits: TimeLimits, i: int, last: int)
  requires
    theorem_applies(run, tid, limits),
    is_idle_from(states(run), tid, i, last),
    yielded(run[i], tid) || was_called_in_last_poll(run, tid, i),
    run[last].time >= run[i].time + limits.max_tick_time,
  ensures
    false,
{
  hide(is_idle);
  hide(keeps_the_rules);
  hide(owns);
  hide(sleeps_are_limited);
  hide(notes_are_right);
  let s = states(run);
  one_owner(s, tid, i);
  let w = choose |w: WorkerId| #[trigger] s[i].has_worker(w) && owns(s[i].workers[w], tid);
  what_stays(s, 0, i);
  let m = next_begin(run, limits, w, i, last);
  assert(is_idle_from(s, tid, i, m));
  its_owner_stays(s, tid, w, i, m);
  what_stays(s, 0, m);
  assert(s[m].has_worker(w) && owns(s[m].workers[w], tid) && begins_at(s, w, m));
  assert(owner_begins(s, tid, m));
}

}
