use vstd::prelude::*;
use crate::composed::spec::types::TaskId;
use crate::in_time::{assumptions::*, code::*, program::*, proof::every_task_finishes::every_task_finishes_is_true, state::*, theorem::*};
use crate::stealing::spec::{assumptions::*, state::*, steps::*};
use crate::utilities::invariants::wakeup_guarantee::*;
use crate::utilities::spec::{events::*, log, log::{Log as TaskLog, *}};
use crate::composed::spec::state::*;
use crate::framework::action_safety::*;

// Two rules for programs, for any run and any limits. Both use the theorem in time, which is proven for the model; what it asks of the code is not proven as a whole (`code.rs`).

verus! {

proof fn states_are(run: TimedRun, i: int)
  requires 0 <= i < run.len(),
  ensures states(run).len() == run.len(), states(run)[i] == run[i].state,
{
}

proof fn log_grows(run: TimedRun, tid: TaskId, i: int, j: int)
  requires
    keeps_the_rules(states(run)),
    0 <= i <= j < run.len(),
    run[i].state.tasks.contains_key(tid),
  ensures
    is_task_log_prefix(run[i].state.tasks[tid], run[j].state.tasks[tid]),
    run[j].state.tasks.contains_key(tid),
  decreases j - i,
{
  if i < j {
    log_grows(run, tid, i, j - 1);
    states_are(run, j - 1);
    states_are(run, j);
    assert(one_step(states(run)[j - 1], states(run)[j - 1 + 1]));
  }
}

proof fn stays_settled(run: TimedRun, tid: TaskId, c: UID, i: int, j: int)
  requires sends_settle(run, tid, c), 0 <= i <= j < run.len(), run[i].settled.contains(c),
  ensures run[j].settled.contains(c),
  decreases j - i,
{
  if i < j { stays_settled(run, tid, c, i, j - 1); }
}

/// The step in which entry k came into the log.
proof fn when_logged(run: TimedRun, tid: TaskId, j: int, k: int) -> (i: int)
  requires
    keeps_the_rules(states(run)),
    0 <= j < run.len(),
    run[0].state.tasks.contains_key(tid) && run[0].state.tasks[tid].len() == 0,
    0 <= k < run[j].state.tasks[tid].len(),
  ensures
    i < j && logs_at(run, tid, i, k),
    run[i + 1].state.tasks[tid][k] == run[j].state.tasks[tid][k],
  decreases j,
{
  log_grows(run, tid, 0, j - 1);
  log_grows(run, tid, j - 1, j);
  if run[j - 1].state.tasks[tid].len() <= k { j - 1 } else { when_logged(run, tid, j - 1, k) }
}

proof fn begin_is_before(l: TaskLog, i: int, b: int)
  requires 0 <= b <= i < l.len(), is_poll_begin(l[b]),
  ensures b <= current_poll_start(l, i) <= i,
  decreases i - b,
{
  if !is_poll_begin(l[i]) { begin_is_before(l, i - 1, b); }
}

/// A poll that ended Pending waits for the one channel that the task may wait for.
proof fn what_it_waits_for(l: TaskLog, end: int, may: Set<UID>) -> (t: int)
  requires utilities_inv(l), waits_only_for(l, may), 0 <= end < l.len(), is_poll_end_pending(l[end]),
  ensures
    in_current_poll_cycle(l, t, end) && 0 <= t < l.len(),
    is_pass_waker(l[t]) && may.contains(get_pass_waker_uid(l[t])),
{
  assert((wakeup_guarantee().acceptance)(l, end));
  assert(has_active_wakeup_source(l, end));
  if has_active_timer_with_waker(l, end) {
    let t = choose |t: int| #[trigger] log::waits_for_timer(l, t, end);
    assert(is_wait(l[t]));
    t
  } else if has_active_io_with_waker(l, end) {
    let (t, r) = choose |t: int, r: bool| #[trigger] log::waits_for_socket(l, t, r, end);
    assert(is_wait(l[t]));
    t
  } else if has_defer_in_current_poll(l, end) {
    let t = choose |t: int| #![trigger l[t]] in_current_poll_cycle(l, t, end) && is_defer(l[t]);
    assert(is_wait(l[t]));
    t
  } else {
    let t = choose |t: int| #![trigger l[t]] in_current_poll_cycle(l, t, end) && is_pass_waker(l[t]);
    assert(is_wait(l[t]));
    t
  }
}

proof fn some_end(l: TaskLog) -> (k: int)
  requires n_poll_ends(l) >= 1,
  ensures 0 <= k < l.len() && is_poll_end(l[k]), n_poll_ends(l.take(k)) == n_poll_ends(l) - 1,
  decreases l.len(),
{
  if is_poll_end(l.last()) {
    assert(l.take(l.len() - 1) == l.drop_last());
    l.len() - 1
  } else {
    let k = some_end(l.drop_last());
    assert(l.drop_last().take(k) == l.take(k));
    k
  }
}

/// RULE 1, for a task that waits for nothing: it is finished in time, and then its entries say what it promised.
pub proof fn finishes_without_waiting(run: TimedRun, tid: TaskId, limits: TimeLimits, promise: Promise, j: int)
  requires
    runs_from_the_start(run, tid, limits, promise),
    promise.may_wait_for == Set::<UID>::empty(),
    run[0].state.limits.max_polls >= 1,
    0 <= j < run.len(),
    run[j].time >= run[0].time + time_to_finish(run, limits),
  ensures
    is_finished(run[j].state, tid),
    (promise.at_finish)(entries_of(run[j].state.tasks[tid])),
{
  every_task_finishes_is_true();
  assert forall |i: int| 0 <= i < run.len() implies !#[trigger] is_idle(states(run)[i], tid) by {
    if is_idle(states(run)[i], tid) {
      assert(logs_fit(run[i], tid));
      let l = run[i].state.tasks[tid];
      let t = what_it_waits_for(l, l.len() - 1, promise.may_wait_for);
    }
  }
  assert forall |i: int| 0 <= i < run.len() implies polls_are_limited(#[trigger] states(run)[i], tid) by {
    states_have_same_limits(run, i);
    let l = run[i].state.tasks[tid];
    if n_polls(run[i].state, tid) >= run[i].state.limits.max_polls {
      let end = some_end(l);
      if is_poll_end_pending(l[end]) { let t = what_it_waits_for(l, end, promise.may_wait_for); }
    }
  }
  assert(theorem_applies(run, tid, limits));
  states_are(run, j);
}

pub proof fn states_have_same_limits(run: TimedRun, i: int)
  requires keeps_the_rules(states(run)), 0 <= i < run.len(),
  ensures run[i].state.limits == run[0].state.limits,
  decreases i,
{
  if i > 0 {
    states_have_same_limits(run, i - 1);
    assert(one_step(states(run)[i - 1], states(run)[i - 1 + 1]));
  }
}

/// If the second poll ended Pending, it began at `begin` and waited for the channel at t.
proof fn the_second_poll_waits(run: TimedRun, tid: TaskId, limits: TimeLimits, promise: Promise, c: UID, i: int) -> (r: (int, int))
  requires
    runs_from_the_start(run, tid, limits, promise),
    promise.may_wait_for == set![c],
    0 <= i < run.len(),
    n_polls(run[i].state, tid) >= 2,
    !is_finished(run[i].state, tid),
  ensures
    0 < r.0 <= r.1 < run[i].state.tasks[tid].len(),
    is_poll_begin(run[i].state.tasks[tid][r.0]),
    run[i].state.tasks[tid][r.1] == waits_for_channel(c),
    waits_only_for(run[i].state.tasks[tid], set![c]),
{
  states_are(run, i);
  let l = run[i].state.tasks[tid];
  assert(polls_fit(states(run)[i], tid) && keeps_promise(states(run)[i].tasks[tid], promise));
  let end = some_end(l);
  let first = some_end(l.take(end));
  assert(l.take(end)[first] == l[first]);
  assert(is_poll_begin(l[first + 1]));
  assert(is_poll_end_pending(l[end]));
  let t = what_it_waits_for(l, end, promise.may_wait_for);
  begin_is_before(l, end, first + 1);
  (first + 1, t)
}

/// It is polled at most twice: before the second poll the channel is settled, so this one does not wait.
proof fn at_most_two_polls(run: TimedRun, sender: TaskId, tid: TaskId, limits: TimeLimits, promise: Promise, c: UID, i: int)
  requires
    runs_from_the_start(run, tid, limits, promise),
    promise.may_wait_for == set![c],
    channel_keeps_its_promises(run, sender, tid, c),
    0 <= i < run.len(),
    n_polls(run[i].state, tid) >= 2,
  ensures
    is_finished(run[i].state, tid),
{
  if !is_finished(run[i].state, tid) {
    let (begin, t) = the_second_poll_waits(run, tid, limits, promise, c, i);
    states_are(run, 0);
    assert(polls_fit(states(run)[0], tid));
    assert(keeps_the_rules(states(run)));
    let l = run[i].state.tasks[tid];
    let b = when_logged(run, tid, i, begin);
    let w = when_logged(run, tid, i, t);
    log_grows(run, tid, 0, b + 1);
    log_grows(run, tid, 0, w + 1);
    log_grows(run, tid, b + 1, i);
    let before = run[b + 1].state.tasks[tid].take(begin);
    assert forall |k: int| 0 <= k < before.len() && is_wait(#[trigger] before[k]) implies
      is_pass_waker(before[k]) && set![c].contains(get_pass_waker_uid(before[k])) by { assert(before[k] == l[k]); }
    assert(run[b].settled.contains(c));
    if w < b { log_grows(run, tid, w + 1, b); }
    stays_settled(run, sender, c, b, w);
  }
}

/// A task that waits only for one channel, on which another task sends in time, meets all conditions of the theorem in time.
pub proof fn theorem_applies_to_a_receiver(
  run: TimedRun, sender: TaskId, tid: TaskId, limits: TimeLimits, promise: Promise, c: UID,
)
  requires
    runs_from_the_start(run, tid, limits, promise),
    promise.may_wait_for == set![c],
    channel_keeps_its_promises(run, sender, tid, c),
    run[0].state.limits.max_polls >= 2,
    // The sender has sent in time.
    forall |i: int| 0 <= i < run.len() && #[trigger] run[i].time >= run[0].time + limits.max_wait_time ==>
      sent_and_ended(run[i].state, sender, c),
  ensures
    theorem_applies(run, tid, limits),
{
  assert forall |i: int| 0 <= i < run.len() && #[trigger] is_idle(states(run)[i], tid) && !yielded(run[i], tid)
    implies is_called_after(run, tid, i, limits.max_wait_time) by {
    assert forall |k: int| #[trigger] is_idle_from(states(run), tid, i, k) implies run[k].time < run[i].time + limits.max_wait_time by {
      if run[k].time >= run[i].time + limits.max_wait_time {
        time_only_grows(run, 0, i);
        assert(is_idle(states(run)[k], tid));
        assert(logs_fit(run[k], tid));
        assert(sent_and_ended(run[k].state, sender, c));
        let l = run[k].state.tasks[tid];
        let t = what_it_waits_for(l, l.len() - 1, promise.may_wait_for);
        assert(l[t] == waits_for_channel(c));
        assert(waits_now_for(run[k].state, tid, c));
      }
    }
  }
  assert forall |i: int| 0 <= i < run.len() implies polls_are_limited(#[trigger] states(run)[i], tid) by {
    states_have_same_limits(run, i);
    if n_polls(run[i].state, tid) >= run[i].state.limits.max_polls { at_most_two_polls(run, sender, tid, limits, promise, c, i); }
  }
}

/// RULE 2, for a task that waits only for one channel, on which another task sends in time: it is finished in time, too.
pub proof fn finishes_after_the_sender(
  run: TimedRun, sender: TaskId, tid: TaskId, limits: TimeLimits, promise: Promise, c: UID, j: int,
)
  requires
    runs_from_the_start(run, tid, limits, promise),
    promise.may_wait_for == set![c],
    channel_keeps_its_promises(run, sender, tid, c),
    run[0].state.limits.max_polls >= 2,
    // The sender has sent in time.
    forall |i: int| 0 <= i < run.len() && #[trigger] run[i].time >= run[0].time + limits.max_wait_time ==>
      sent_and_ended(run[i].state, sender, c),
    0 <= j < run.len(),
    run[j].time >= run[0].time + time_to_finish(run, limits),
  ensures
    is_finished(run[j].state, tid),
    (promise.at_finish)(entries_of(run[j].state.tasks[tid])),
{
  every_task_finishes_is_true();
  theorem_applies_to_a_receiver(run, sender, tid, limits, promise, c);
  states_are(run, j);
}

/// Its log says that it sent, and the poll in which it did so has ended.
pub open spec fn sent_and_ended(s: RuntimeState, sender: TaskId, c: UID) -> bool {
  let l = s.tasks[sender];
  s.tasks.contains_key(sender) && exists |k: int, end: int| 0 <= k < end < l.len() && settles(#[trigger] l[k], c) && is_poll_end(#[trigger] l[end])
}

pub proof fn time_only_grows(run: TimedRun, i: int, j: int)
  requires time_goes_on(run), 0 <= i <= j < run.len(),
  ensures run[i].time <= run[j].time,
  decreases j - i,
{
  if i < j { time_only_grows(run, i, j - 1); assert(run[j - 1].time <= run[j - 1 + 1].time); }
}

/// What a finished task promised to have sent, it has sent.
pub proof fn a_finished_task_has_sent(run: TimedRun, sender: TaskId, limits: TimeLimits, promise: Promise, c: UID, i: int)
  requires
    runs_from_the_start(run, sender, limits, promise),
    0 <= i < run.len(),
    is_finished(run[i].state, sender),
    has_settled(entries_of(run[i].state.tasks[sender]), c),
  ensures
    sent_and_ended(run[i].state, sender, c),
{
  states_are(run, i);
  let l = run[i].state.tasks[sender];
  let f = entries_of(l);
  let n = choose |n: int| 0 <= n < f.len() && settles(#[trigger] f[n], c);
  assert(f.contains(f[n]));
  entry_is_in_the_log(l, f[n]);
  let k = choose |k: int| 0 <= k < l.len() && l[k] == f[n];
  assert(is_poll_end(l[l.len() - 1]));
  assert(settles(l[k], c));
}

pub proof fn entry_is_in_the_log(l: TaskLog, e: UtilityEvent)
  requires entries_of(l).contains(e),
  ensures l.contains(e),
  decreases l.len(),
{
  reveal(Seq::filter);
  if l.len() > 0 {
    let rest = l.drop_last();
    if l.last() != e {
      assert(rest.filter(|e| is_entry(e)).contains(e)) by {
        let f = l.filter(|e| is_entry(e));
        let i = f.index_of(e);
        assert(i < rest.filter(|e| is_entry(e)).len());
        assert(rest.filter(|e| is_entry(e))[i] == e);
      }
      entry_is_in_the_log(rest, e);
      let k = rest.index_of(e);
      assert(l[k] == e);
    } else {
      assert(l[l.len() - 1] == e);
    }
  }
}

}
