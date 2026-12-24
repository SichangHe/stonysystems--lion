use vstd::prelude::*;
use crate::composed::spec::{alignment::waits_since, types::TaskId};
use crate::stealing::proof::{example_run_with_a_timer::*, run_facts::*};
use crate::stealing::spec::{assumptions::*, state::*, steps::*, theorem::*};
use crate::utilities::invariants::wakeup_guarantee::*;
use crate::utilities::spec::{events as ue, log as ul};

// A third whole run, in which ours was stolen and then waits for a socket of its old worker. It keeps to everything that the theorem assumes.
//
// Both workers do the same as in `example_run_with_a_timer.rs`. Only ours asks for something else: in its first poll at worker 1, it waits to
// read from socket 5 of worker 0. At step 15, ours is woken.
//
// This shows that the assumptions fit together. It is NOT a real run of Lion: the wake comes from nowhere. Worker 0 hangs all along,
// so it does not hear the socket, and nobody is there who set the timer in the log of worker 1. The assumptions do not ask who wakes ours.

verus! {

// === What ours does ===

pub open spec fn asks_elsewhere() -> ul::Log {
  seq![
    ue::UtilityEvent::Inbound(ue::InboundCall::Poll { result: None }),
    ue::UtilityEvent::Outbound(ue::OutboundCall::SetWaker {
      resource_id: ue::ResourceId { worker: 0, number: 5 }, interest: ue::Interest::Readable, result: Some(()) }),
    ue::UtilityEvent::Inbound(ue::InboundCall::Poll { result: Some(ue::PollResult::Pending) }),
  ]
}

pub open spec fn and_then_ends() -> ul::Log {
  asks_elsewhere() + seq![
    ue::UtilityEvent::Inbound(ue::InboundCall::Poll { result: None }),
    ue::UtilityEvent::Inbound(ue::InboundCall::Poll { result: Some(ue::PollResult::Ready) }),
  ]
}

pub open spec fn waiting_state(tid: TaskId, limits: Limits, n: int) -> RuntimeState {
  RuntimeState {
    tasks: if n <= 4 { Map::empty() } else { Map::empty().insert(tid, if n <= 18 { asks_elsewhere() } else { and_then_ends() }) },
    events: Map::empty(),
    ..timer_state(tid, limits, n)
  }
}

pub open spec fn waiting_run(tid: TaskId, limits: Limits) -> Run {
  Seq::new(timer_run(tid, limits).len(), |n: int| waiting_state(tid, limits, n))
}

pub open spec fn enough_for_the_wait(limits: Limits) -> bool {
  enough_for_the_timer(limits) && limits.max_wake_ticks >= 3
}

/// It asked for a wake by the socket of worker 0, and for nothing else.
proof fn what_it_asks_for()
  ensures
    ({
      let l = asks_elsewhere();
      &&& utilities_inv(l) && ul::has_active_wakeup_source(l, 2) && !ul::has_defer_in_current_poll(l, 2)
      &&& ul::waits_for_socket(l, 1, true, 2)
      &&& forall |t: int| #[trigger] waits_since(l, t) ==> t == 1
      &&& forall |t: int| !#[trigger] ul::waits_for_timer(l, t, 2)
    }),
{
  let l = asks_elsewhere();
  reveal_with_fuel(ul::find_last_poll_begin, 4);
  assert(ul::in_current_poll_cycle(l, 1, 2));
  assert(ul::waits_for_socket(l, 1, true, 2));
  let wake = wakeup_guarantee();
  assert forall |i: int| #[trigger] (wake.acceptance)(l, i) implies (wake.validity)(l, i) by { assert(i == 2); }
}

// === The same workers ===

/// What it says: where ours is does not depend on what it asks for. Why: all of this is read from the workers.
proof fn as_in_the_other_run(tid: TaskId, limits: Limits, n: int)
  requires
    n >= 0,
    enough_for_the_wait(limits),
  ensures
    ({
      let s = waiting_state(tid, limits, n);
      &&& is_idle(s, tid) <==> 5 <= n <= 15
      &&& n >= 19 ==> is_finished(s, tid)
      &&& n <= 4 ==> is_somewhere(s, tid)
      &&& has_one_owner(s, tid)
      &&& polls_are_limited(s, tid) && queues_are_limited(s, tid)
      &&& owns(s.workers[0], tid) <==> n <= 2
      &&& s.workers.len() == 2
    }),
{
  hide(owns);
  hide(has_task);
  hide(waiting);
  let (s, o) = (waiting_state(tid, limits, n), timer_state(tid, limits, n));
  when_it_is_idle(tid, limits, n);
  its_owner(tid, limits, n);
  the_limits_hold(tid, limits, n);
  assert forall |w: WorkerId| #[trigger] s.has_worker(w) == o.has_worker(w) by { }
  assert(is_somewhere(s, tid) == is_somewhere(o, tid)) by {
    if is_somewhere(o, tid) {
      let w = choose |w: WorkerId| #[trigger] o.has_worker(w) && has_task(o.workers[w], tid);
      assert(s.has_worker(w));
    }
    if is_somewhere(s, tid) {
      let w = choose |w: WorkerId| #[trigger] s.has_worker(w) && has_task(s.workers[w], tid);
      assert(o.has_worker(w));
    }
  }
  assert(was_polled(s, tid) == was_polled(o, tid)) by {
    if was_polled(o, tid) {
      let w = choose |w: WorkerId| #[trigger] o.has_worker(w) && crate::executor::spec::log::has_poll_for_id(o.workers[w].log, tid);
      assert(s.has_worker(w));
    }
    if was_polled(s, tid) {
      let w = choose |w: WorkerId| #[trigger] s.has_worker(w) && crate::executor::spec::log::has_poll_for_id(s.workers[w].log, tid);
      assert(o.has_worker(w));
    }
  }
  assert(has_one_owner(s, tid)) by {
    let w = choose |w: WorkerId| #[trigger] o.has_worker(w) && owns(o.workers[w], tid);
    assert(s.has_worker(w));
    assert forall |v: WorkerId, w: WorkerId| #[trigger] s.has_worker(v) && #[trigger] s.has_worker(w)
      && owns(s.workers[v], tid) && owns(s.workers[w], tid) implies v == w by { assert(o.has_worker(v) && o.has_worker(w)); }
  }
  assert(queues_are_limited(s, tid)) by {
    assert forall |w: WorkerId| #[trigger] s.has_worker(w) implies {
      &&& waiting(s.workers[w]).contains(tid) ==> waiting(s.workers[w]).len() <= s.limits.max_local_q
      &&& s.workers[w].carries.contains(tid) ==> s.workers[w].carries.len() <= s.limits.max_local_q
    } by { assert(o.has_worker(w)); }
  }
  polls_of_the_same(s, o, tid, 2);
}

proof fn polls_of_the_same(s: RuntimeState, o: RuntimeState, tid: TaskId, n: nat)
  requires
    s.workers == o.workers,
  ensures
    n_polls_on(s, tid, n) == n_polls_on(o, tid, n),
  decreases n,
{
  if n > 0 { polls_of_the_same(s, o, tid, (n - 1) as nat); }
}

proof fn the_same_ticks(tid: TaskId, limits: Limits, n: int)
  requires
    0 <= n < timer_run(tid, limits).len(),
  ensures
    ticks_of_task(waiting_run(tid, limits), tid, n) == ticks_of_task(timer_run(tid, limits), tid, n),
  decreases n,
{
  hide(owns);
  if n > 0 {
    the_same_ticks(tid, limits, n - 1);
    let (a, b) = (waiting_run(tid, limits), timer_run(tid, limits));
    if owner_begins(a, tid, n) {
      let w = choose |w: WorkerId| #[trigger] a[n].has_worker(w) && owns(a[n].workers[w], tid) && begins_at(a, w, n);
      assert(b[n].has_worker(w) && begins_at(b, w, n));
    }
    if owner_begins(b, tid, n) {
      let w = choose |w: WorkerId| #[trigger] b[n].has_worker(w) && owns(b[n].workers[w], tid) && begins_at(b, w, n);
      assert(a[n].has_worker(w) && begins_at(a, w, n));
    }
  }
}

/// A step says nothing about what a task asks for.
proof fn the_same_step(s: RuntimeState, s2: RuntimeState, o: RuntimeState, o2: RuntimeState, step: Step)
  requires
    s.workers == o.workers,
    s2.workers == o2.workers,
    does(o, o2, step),
  ensures
    does(s, s2, step),
{
  hide(owns);
  hide(waiting);
  hide(may_steal);
  hide(may_be_stolen);
  hide(may_log);
  assert forall |v: WorkerId| #[trigger] s.has_worker(v) == o.has_worker(v) by { }
}

proof fn it_is_a_run_too(tid: TaskId, limits: Limits)
  requires
    limits.per_tick >= 1,
  ensures
    keeps_the_rules(waiting_run(tid, limits)),
{
  hide(worker_ok);
  hide(does);
  let run = waiting_run(tid, limits);
  assert(run[0] == waiting_state(tid, limits, 0));
  assert forall |i: int, w: WorkerId| 0 <= i < run.len() && #[trigger] run[i].has_worker(w)
    implies worker_ok(run[i].workers[w], run[0].limits.per_tick) by {
    both_are_ok(tid, i, limits.per_tick);
    assert(w == 0 || w == 1);
  }
  assert forall |i: int| #![trigger run[i]] 0 <= i < run.len() - 1 implies one_step(run[i], run[i + 1]) by {
    let (s, s2) = (waiting_state(tid, limits, i), waiting_state(tid, limits, i + 1));
    let (o, o2) = (timer_state(tid, limits, i), timer_state(tid, limits, i + 1));
    this_step_is_allowed(tid, limits, i);
    the_same_step(s, s2, o, o2, timer_step(tid, i));
    assert(only_grows(s, s2)) by {
      assert forall |w: WorkerId| #[trigger] s.has_worker(w) implies s.workers[w].reactor.is_prefix_of(s2.workers[w].reactor) by {
        assert(o.has_worker(w));
      }
      assert(asks_elsewhere() =~= and_then_ends().subrange(0, 3));
    }
  }
}

// === The run ===

/// It waits for nothing at its owner, worker 1.
proof fn it_waits_only_elsewhere(tid: TaskId, limits: Limits, n: int)
  requires
    5 <= n <= 15,
    enough_for_the_wait(limits),
  ensures
    waits_only_elsewhere(waiting_state(tid, limits, n), tid),
    task_log_fits(waiting_state(tid, limits, n), tid),
    !waker_was_called(waiting_state(tid, limits, n), tid),
{
  hide(owns);
  hide(utilities_inv);
  let s = waiting_state(tid, limits, n);
  what_it_asks_for();
  as_in_the_other_run(tid, limits, n);
  assert(!is_at_owner(s, tid, 1));
  assert forall |t: int, reading: bool| #[trigger] ul::waits_for_socket(s.tasks[tid], t, reading, 2) implies t == 1 by {
    assert(waits_since(s.tasks[tid], t));
  }
}

proof fn this_environment_is_ok(tid: TaskId, limits: Limits)
  requires
    enough_for_the_wait(limits),
  ensures
    environment_ok(waiting_run(tid, limits), tid),
{
  hide(is_idle);
  hide(ticks_of_task);
  hide(polls_are_limited);
  hide(queues_are_limited);
  hide(task_log_fits);
  hide(waits_only_elsewhere);
  hide(waker_was_called);
  let run = waiting_run(tid, limits);
  assert forall |i: int| 0 <= i < run.len() implies polls_are_limited(#[trigger] run[i], tid) && queues_are_limited(run[i], tid)
    && task_log_fits(run[i], tid) by {
    as_in_the_other_run(tid, limits, i);
    if 5 <= i <= 15 { it_waits_only_elsewhere(tid, limits, i); } else { reveal(task_log_fits); }
  }
  assert forall |i: int, j: int| #[trigger] is_idle_from(run, tid, i, j) implies {
    &&& 5 <= i <= j <= 15 && run[i].tasks[tid] == asks_elsewhere() && run[j].tasks[tid] == asks_elsewhere()
    &&& !waker_was_called(run[i], tid) && !after_ticks(run, tid, i, j, 3)
    &&& forall |t: int| #[trigger] waits_since(run[i].tasks[tid], t) ==> !is_at_owner(run[i], tid, t)
  } by {
    assert(is_idle(run[i], tid) && is_idle(run[j], tid));
    as_in_the_other_run(tid, limits, i);
    as_in_the_other_run(tid, limits, j);
    it_waits_only_elsewhere(tid, limits, i);
    reveal(waits_only_elsewhere);
    the_same_ticks(tid, limits, i);
    the_same_ticks(tid, limits, j);
    ticks_while_idle(tid, limits, i);
    ticks_while_idle(tid, limits, j);
  }
  assert(timers_behave(run, tid)) by {
    assert forall |i: int, j: int, t: int| #[trigger] is_idle_from(run, tid, i, j)
      && #[trigger] ul::waits_for_timer(run[i].tasks[tid], t, run[i].tasks[tid].len() - 1) implies !is_at_owner(run[i], tid, t) by {
      assert(waits_since(run[i].tasks[tid], t));
    }
  }
  assert(sockets_behave(run, tid)) by {
    assert forall |i: int, j: int, t: int, reading: bool| #[trigger] is_idle_from(run, tid, i, j)
      && #[trigger] ul::waits_for_socket(run[i].tasks[tid], t, reading, run[i].tasks[tid].len() - 1)
      implies !is_at_owner(run[i], tid, t) by {
      assert(waits_since(run[i].tasks[tid], t));
    }
  }
}

/// What it says: this run keeps to all that the theorem assumes, for any limits that are large enough. Ours is stolen at step 2. From step 5 to
/// step 15 it waits only for a socket of worker 0, its old one. In the last state, `ticks_to_finish` ticks are counted.
pub proof fn the_assumptions_can_hold_with_a_wait_elsewhere(tid: TaskId, limits: Limits)
  requires
    enough_for_the_wait(limits),
  ensures
    ({
      let run = waiting_run(tid, limits);
      &&& theorem_applies(run, tid)
      &&& owns(run[2].workers[0], tid) && owns(run[3].workers[1], tid)
      &&& is_idle_from(run, tid, 5, 15) && waits_only_elsewhere(run[5], tid)
      &&& ticks_of_task(run, tid, run.len() - 1) >= ticks_to_finish(limits)
      &&& is_finished(run.last(), tid)
    }),
{
  hide(keeps_the_rules);
  hide(environment_ok);
  hide(owns);
  hide(is_idle);
  hide(has_one_owner);
  hide(waits_only_elsewhere);
  let run = waiting_run(tid, limits);
  it_is_a_run_too(tid, limits);
  this_environment_is_ok(tid, limits);
  its_owner(tid, limits, 2);
  its_owner(tid, limits, 3);
  as_in_the_other_run(tid, limits, 0);
  as_in_the_other_run(tid, limits, run.len() - 1);
  assert forall |k: int| 5 <= k <= 15 implies is_idle(#[trigger] run[k], tid) by { as_in_the_other_run(tid, limits, k); }
  it_waits_only_elsewhere(tid, limits, 5);
  each_tick_counts(tid, limits, ticks_to_finish(limits));
  the_same_ticks(tid, limits, run.len() - 1);
}

}
