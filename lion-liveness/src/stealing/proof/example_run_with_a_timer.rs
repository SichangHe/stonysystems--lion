use vstd::prelude::*;
use crate::composed::proof::example_run::{
  both_polls, first_poll, joined, nothing_there, plain_flags, reactor_after, reactor_log_rules,
  sleeps, task_events, task_log_rules, tick_begins, tick_ends, timer_set, timer_wake,
};
use crate::composed::spec::{assumptions::count_polls_for_tid, runtime::copied, types::TaskId, wakes::timer_waker_called};
use crate::executor::invariants::{fifo_task_selection::*, valid_task_polling::*};
use crate::executor::spec::events::*;
use crate::executor::spec::log::*;
use crate::executor::spec::types::PollResult;
use crate::reactor::invariants::{reactor_inv, wake_on_expired::timer_not_deregistered_through};
use crate::reactor::spec::log::Log as ReactorLog;
use crate::stealing::proof::{example_run::*, one_step::*, run_facts::*};
use crate::stealing::spec::{assumptions::*, state::*, steps::*, theorem::*};
use crate::utilities::spec::log as ul;
use lion_executor_spec::fifo_queue::just_stolen;

// A second whole run, in which ours waits for a timer after it was stolen. It keeps to everything that the theorem assumes.
//
// Ours waits at worker 0, which hangs all along. The ticks of worker 1:
//   1. It finds its queue empty, steals ours, and polls it. Ours sets a timer at the reactor of worker 1, for millisecond 2. The clock shows 1.
//   2. Nothing to do. The clock shows 1 again.
//   3. The clock shows 2, and the timer wakes ours. The rest of the tick polls it, and it is finished.
//   4 and later: nothing to do.
// `example_run_with_a_wait_elsewhere.rs` has the same run, but ours waits for a socket of its old worker. NOT TRIED in any run: a socket of
// the owner.

verus! {

// === The logs ===

pub open spec fn queue_a(tid: TaskId) -> Seq<QueueEvent> {
  seq![joined(tid, How::Spawned), QueueEvent::StolenBy { ids: seq![tid], thief: 1 }]
}

pub open spec fn queue_b(tid: TaskId) -> Seq<QueueEvent> {
  seq![QueueEvent::StolenFrom { first: tid, rest: Seq::empty(), victim: 0 }, joined(tid, How::Woken)]
}

/// Event i in the log of worker 1.
pub open spec fn event_b(tid: TaskId, i: int) -> ExecutorEvent {
  if i == 0 || i == 7 || i == 11 { tick_begins() }
  else if i == 1 || i == 4 || i == 8 || i == 12 { nothing_there() }
  else if i == 2 { ExecutorEvent::Queue(queue_b(tid)[0]) }
  else if i == 3 { poll_of(tid, PollResult::Pending, 0) }
  else if i == 5 || i == 9 || i == 13 { sleeps() }
  else if i == 6 || i == 10 || i == 16 { tick_ends() }
  else if i == 14 { ExecutorEvent::Queue(queue_b(tid)[1]) }
  else if i == 15 { poll_of(tid, PollResult::Ready(()), 1) }
  else { of_an_empty_tick((i - 17) % 4) }
}

pub open spec fn log_b(tid: TaskId, k: nat) -> Log { Seq::new(k, |i: int| event_b(tid, i)) }

/// How many events worker 1 has logged after n steps. The other steps are: 3, the steal; 16, the wake; 18, it takes ours for its poll.
pub open spec fn n_b(n: int) -> nat {
  if n <= 2 { n as nat }
  else if n <= 15 { (n - 1) as nat }
  else if n <= 17 { (n - 2) as nat }
  else { (n - 3) as nat }
}

/// In how many ticks it has looked at the clock, after k events. It does so while it sleeps.
pub open spec fn rounds_b(k: nat) -> nat {
  if k <= 5 { 0 } else if k <= 9 { 1 } else if k <= 13 { 2 } else if k <= 19 { 3 } else { (4 + (k - 20) / 4) as nat }
}

/// Ours sets its timer in its poll, and the rest comes tick by tick.
pub open spec fn reactor_b(k: nat) -> ReactorLog {
  if 4 <= k <= 5 { seq![timer_set()] } else { reactor_after(rounds_b(k)) }
}

pub open spec fn worker_a(tid: TaskId, n: int) -> Worker {
  Worker {
    queue: queue_a(tid).take(if n <= 2 { 1 } else { 2 }), log: Seq::empty(), reactor: Seq::empty(), taken: 0, carries: Seq::empty(),
  }
}

pub open spec fn worker_b(tid: TaskId, n: int) -> Worker {
  Worker {
    queue: queue_b(tid).take(if n <= 3 { 0 } else if n <= 15 { 1 } else { 2 }),
    log: log_b(tid, n_b(n)),
    reactor: reactor_b(n_b(n)),
    taken: if n == 18 { 1 } else { 0 },
    carries: if n == 3 { seq![tid] } else { Seq::empty() },
  }
}

/// The state after n steps. From step 5 to step 15, ours waits for its timer.
pub open spec fn timer_state(tid: TaskId, limits: Limits, n: int) -> RuntimeState {
  RuntimeState {
    workers: seq![worker_a(tid, n), worker_b(tid, n)],
    tasks: if n <= 4 { Map::empty() } else { Map::empty().insert(tid, if n <= 18 { first_poll() } else { both_polls() }) },
    events: if n <= 4 { Map::empty() } else { Map::empty().insert((tid, 1int), (1int, 0int)) },
    limits,
  }
}

/// Steps 1 to 20 are the first three ticks. Then each 4 steps are a tick.
pub open spec fn timer_run(tid: TaskId, limits: Limits) -> Run {
  Seq::new(21 + 4 * ticks_to_finish(limits), |n: int| timer_state(tid, limits, n))
}

pub open spec fn enough_for_the_timer(limits: Limits) -> bool {
  limits.per_tick >= 1 && limits.max_local_q >= 1 && limits.max_polls >= 2 && limits.max_timer_ticks >= 2
}

// === The logs keep the rules ===

spec fn shown_b(tid: TaskId, k: nat) -> Seq<TaskId> {
  if k == 15 { seq![tid] } else { seq![] }
}

spec fn seen_b(k: nat) -> int {
  if k <= 2 { 0 } else if k <= 14 { 1 } else { 2 }
}

proof fn log_b_facts(tid: TaskId, k: nat, per_tick: nat)
  ensures
    log_rules(log_b(tid, k), per_tick),
    fifo_queue_at(log_b(tid, k), k as int) == shown_b(tid, k),
    copied(log_b(tid, k)) == queue_b(tid).take(seen_b(k)),
  decreases k,
{
  let l = log_b(tid, k);
  if k == 0 {
    assert(l =~= Seq::empty());
    the_empty_log(per_tick);
    assert(copied(l) =~= queue_b(tid).take(0));
  } else {
    let before = (k - 1) as nat;
    let (a, e) = (log_b(tid, before), event_b(tid, k - 1));
    log_b_facts(tid, before, per_tick);
    assert(l =~= a.push(e));
    one_more_event(a, e);
    assert(fifo_queue_at(l, k as int) =~= shown_b(tid, k));
    assert(copied(l) =~= queue_b(tid).take(seen_b(k)));
    fifo_queue_prefix_preserved(a, l, k - 1);
    this_event_is_ok(tid, k, per_tick);
    one_more_keeps(a, e, per_tick);
  }
}

proof fn this_event_is_ok(tid: TaskId, k: nat, per_tick: nat)
  requires
    k >= 1,
    fifo_queue_at(log_b(tid, k), k - 1) == shown_b(tid, (k - 1) as nat),
  ensures
    event_ok(log_b(tid, k), k - 1, per_tick),
{
  let l = log_b(tid, k);
  let i = k - 1;
  let e = l[i];
  assert(e == event_b(tid, i));
  if i == 2 {
    assert(is_found_empty_at(l, 1) && no_tick_begin_between(l, 1, 2));
  } else if i == 3 || i == 15 {
    assert(l[2] == event_b(tid, 2) && brings(l[2], tid));
    if i == 3 { assert(just_stolen(l, 3, tid)); }
    assert(tid_was_spawned_before(l, i, tid));
    assert forall |j: int| 0 <= j < i && is_poll_task(#[trigger] l[j]) implies
      get_poll_result(l[j]) == PollResult::<()>::Pending by { assert(l[j] == event_b(tid, j)); }
  } else if is_tick_end(e) {
    let begin = if i == 6 { 0 } else if i == 10 { 7 } else if i == 16 { 11 } else { i - 3 };
    if i == 16 {
      crate::stealing::proof::one_tick::last_begin_is(l, 11, 16);
      assert(is_found_empty_at(l, 12));
      assert(is_park_at(l, 13) && no_tick_begin_between(l, 13, 16));
    } else {
      an_empty_tick_ends(l, begin, i);
    }
  }
}

/// The log of the reactor between two ticks, and that it only grows.
proof fn reactor_b_facts(tid: TaskId, k: nat)
  ensures
    k == 0 || is_tick_end(event_b(tid, k - 1)) ==> reactor_inv(reactor_b(k)),
    reactor_b(k).is_prefix_of(reactor_b(k + 1)),
{
  let (r, r2) = (rounds_b(k), rounds_b(k + 1));
  reactor_log_rules(r);
  assert(r2 == r || r2 == r + 1);
  assert(reactor_after((r + 1) as nat).subrange(0, reactor_after(r).len() as int) =~= reactor_after(r));
  assert(reactor_after(0) =~= Seq::empty());
  if 4 <= k <= 5 {
    reveal_with_fuel(reactor_after, 2);
    assert(reactor_after(1)[0] == timer_set());
  }
}

// === The states ===

pub proof fn both_are_ok(tid: TaskId, n: int, per_tick: nat)
  requires
    n >= 0,
  ensures
    worker_ok(worker_a(tid, n), per_tick),
    worker_ok(worker_b(tid, n), per_tick),
    waiting(worker_a(tid, n)) == if n <= 2 { seq![tid] } else { Seq::<TaskId>::empty() },
    waiting(worker_b(tid, n)) == if 16 <= n <= 17 { seq![tid] } else { Seq::<TaskId>::empty() },
{
  let (a, b) = (worker_a(tid, n), worker_b(tid, n));
  let k = n_b(n);
  log_b_facts(tid, k, per_tick);
  the_empty_log(per_tick);
  an_empty_reactor_log();
  reactor_b_facts(tid, k);
  reveal_with_fuel(after_all, 3);
  assert(waiting(a) =~= if n <= 2 { seq![tid] } else { Seq::<TaskId>::empty() });
  assert(waiting(b) =~= if 16 <= n <= 17 { seq![tid] } else { Seq::<TaskId>::empty() });
  if k > 0 { assert(b.log.last() == event_b(tid, k - 1)); }
  if n == 3 { assert(is_found_empty_at(b.log, 1)); assert(may_steal(b.log)); }
}

/// Worker 0 owns ours until the steal, and worker 1 from then on.
pub proof fn its_owner(tid: TaskId, limits: Limits, n: int)
  requires
    n >= 0,
  ensures
    owns(worker_a(tid, n), tid) <==> n <= 2,
    owns(worker_b(tid, n), tid) <==> n >= 3,
    has_one_owner(timer_state(tid, limits, n), tid),
{
  reveal_with_fuel(came_to_stay, 3);
  let s = timer_state(tid, limits, n);
  let (p, q) = (queue_a(tid), queue_b(tid));
  assert(p.take(2).drop_last() =~= p.take(1));
  assert(p.take(1).drop_last() =~= p.take(0));
  assert(q.take(2).drop_last() =~= q.take(1));
  assert(q.take(1).drop_last() =~= q.take(0));
  assert(seq![tid][0] == tid);
  assert(came_to_stay(p.take(1), tid) && !came_to_stay(p.take(2), tid));
  assert(q.take(1).last() == q[0]);
  if n == 3 { assert(worker_b(tid, n).carries[0] == tid); }
  assert(s.has_worker(0) && s.has_worker(1));
}

pub open spec fn timer_step(tid: TaskId, n: int) -> Step {
  if n == 2 { Step::Steals { thief: 1, victim: 0, n: 1 } }
  else if n == 3 { Step::PutsDown { thief: 1, victim: 0 } }
  else if n == 15 { Step::Joins { w: 1, task: Joined { id: tid, how: How::Woken } } }
  else if n == 16 { Step::Copies { w: 1 } }
  else if n == 17 { Step::Takes { w: 1, n: 1 } }
  else { Step::Logs { w: 1, e: event_b(tid, n_b(n) as int) } }
}

pub proof fn this_step_is_allowed(tid: TaskId, limits: Limits, n: int)
  requires
    n >= 0,
    limits.per_tick >= 1,
  ensures
    does(timer_state(tid, limits, n), timer_state(tid, limits, n + 1), timer_step(tid, n)),
    one_step(timer_state(tid, limits, n), timer_state(tid, limits, n + 1)),
{
  hide(worker_ok);
  hide(owns);
  hide(reactor_after);
  let (s, s2) = (timer_state(tid, limits, n), timer_state(tid, limits, n + 1));
  let (a, b, a2, b2) = (s.workers[0], s.workers[1], s2.workers[0], s2.workers[1]);
  let k = n_b(n);
  both_are_ok(tid, n, limits.per_tick);
  its_owner(tid, limits, n);
  log_b_facts(tid, k, limits.per_tick);
  reactor_b_facts(tid, k);
  if k > 0 { assert(b.log.last() == event_b(tid, k - 1)); }
  if n_b(n + 1) == k + 1 { assert(b2.log =~= b.log.push(event_b(tid, k as int))); }
  assert(does(s, s2, timer_step(tid, n))) by {
    if n == 2 {
      assert(waiting(a).take(1) =~= seq![tid]);
      assert(a2.queue =~= a.queue.push(QueueEvent::StolenBy { ids: seq![tid], thief: 1 }));
      assert(is_found_empty_at(b.log, 1));
      assert(may_steal(b.log));
      assert(may_be_stolen(a, tid)) by { reveal(owns); }
    } else if n == 3 {
      assert(b.carries.skip(1) =~= Seq::empty());
      assert(b2.queue =~= b.queue.push(queue_b(tid)[0]));
    } else if n == 15 {
      assert(b2.queue =~= b.queue.push(joined(tid, How::Woken)));
    } else if n == 17 {
      nothing_is_new(b);
    }
  }
  assert(only_grows(s, s2)) by {
    assert forall |w: WorkerId| #[trigger] s.has_worker(w) implies s.workers[w].reactor.is_prefix_of(s2.workers[w].reactor) by { }
    assert(first_poll() =~= both_polls().subrange(0, 3));
  }
}

proof fn it_is_a_run(tid: TaskId, limits: Limits)
  requires
    limits.per_tick >= 1,
  ensures
    keeps_the_rules(timer_run(tid, limits)),
{
  hide(worker_ok);
  hide(one_step);
  let run = timer_run(tid, limits);
  assert(run[0] == timer_state(tid, limits, 0));
  assert forall |i: int, w: WorkerId| 0 <= i < run.len() && #[trigger] run[i].has_worker(w)
    implies worker_ok(run[i].workers[w], run[0].limits.per_tick) by {
    both_are_ok(tid, i, limits.per_tick);
    assert(w == 0 || w == 1);
  }
  assert forall |i: int| #![trigger run[i]] 0 <= i < run.len() - 1 implies one_step(run[i], run[i + 1]) by {
    this_step_is_allowed(tid, limits, i);
  }
}

// === Ours is idle from step 5 to step 15 ===

pub proof fn when_it_is_idle(tid: TaskId, limits: Limits, n: int)
  requires
    n >= 0,
  ensures
    is_idle(timer_state(tid, limits, n), tid) <==> 5 <= n <= 15,
    n >= 19 ==> is_finished(timer_state(tid, limits, n), tid),
    n <= 4 ==> is_somewhere(timer_state(tid, limits, n), tid),
{
  hide(owns);
  hide(worker_ok);
  let s = timer_state(tid, limits, n);
  let (a, b) = (s.workers[0], s.workers[1]);
  both_are_ok(tid, n, 1);
  its_owner(tid, limits, n);
  log_b_facts(tid, n_b(n), 1);
  assert(s.has_worker(0) && s.has_worker(1));
  assert forall |i: int| 0 <= i < b.log.len() implies #[trigger] b.log[i] == event_b(tid, i) by { }
  if n <= 2 {
    assert(waiting(a)[0] == tid);
  } else if n == 3 {
    assert(b.carries[0] == tid);
  } else if n == 4 {
    assert(b.log.last() == event_b(tid, 2));
    assert(has_in_hand(b, tid));
  } else if n <= 15 {
    assert(is_poll_task_for_id_at(b.log, 3, tid) && b.log[3] == b.log[3]);
    assert(was_polled(s, tid));
    assert(!is_finished(s, tid)) by {
      assert forall |w: WorkerId, i: int| s.has_worker(w) implies !#[trigger] is_poll_ready_for_id_at(s.workers[w].log, i, tid) by {
        if w == 1 && 0 <= i < b.log.len() { assert(b.log[i] == event_b(tid, i)); }
      }
    }
    assert(!is_somewhere(s, tid)) by {
      assert(b.log.last() == event_b(tid, n_b(n) - 1));
      assert(!has_in_hand(b, tid));
      assert forall |w: WorkerId| #[trigger] s.has_worker(w) implies !has_task(s.workers[w], tid) by { assert(w == 0 || w == 1); }
    }
  } else if n <= 17 {
    assert(waiting(b)[0] == tid);
  } else if n == 18 {
    assert(fifo_queue_at(b.log, b.log.len() as int)[0] == tid);
    assert(has_in_hand(b, tid));
  } else {
    assert(is_poll_ready_for_id_at(s.workers[1].log, 15, tid));
  }
}

proof fn how_often_polled(tid: TaskId, k: nat)
  requires
    k <= 15,
  ensures
    count_polls_for_tid(log_b(tid, k), tid) <= 1,
    k <= 3 ==> count_polls_for_tid(log_b(tid, k), tid) == 0,
  decreases k,
{
  if k > 0 {
    how_often_polled(tid, (k - 1) as nat);
    assert(log_b(tid, k).subrange(0, k - 1) =~= log_b(tid, (k - 1) as nat));
  }
}

pub proof fn the_limits_hold(tid: TaskId, limits: Limits, n: int)
  requires
    n >= 0,
    enough_for_the_timer(limits),
  ensures
    polls_are_limited(timer_state(tid, limits, n), tid),
    queues_are_limited(timer_state(tid, limits, n), tid),
{
  both_are_ok(tid, n, 1);
  when_it_is_idle(tid, limits, n);
  if n <= 18 {
    how_often_polled(tid, n_b(n));
    reveal_with_fuel(n_polls_on, 3);
  }
}

/// How many ticks are counted while ours waits.
pub proof fn ticks_while_idle(tid: TaskId, limits: Limits, n: int)
  requires
    0 <= n <= 15,
    limits.per_tick >= 1,
  ensures
    ticks_of_task(timer_run(tid, limits), tid, n) == if n <= 8 { 0nat } else if n <= 12 { 1 } else { 2 },
  decreases n,
{
  hide(keeps_the_rules);
  hide(owns);
  hide(has_one_owner);
  if n > 0 {
    ticks_while_idle(tid, limits, n - 1);
    let run = timer_run(tid, limits);
    it_is_a_run(tid, limits);
    its_owner(tid, limits, 0);
    its_owner(tid, limits, n);
    assert(run[0].has_worker(0) && run[0].has_worker(1));
    assert(run[n] == timer_state(tid, limits, n) && run[n - 1] == timer_state(tid, limits, n - 1));
    if n_b(n) > 0 { assert(run[n].workers[1].log.last() == event_b(tid, n_b(n) - 1)); }
    only_its_ticks_count(run, tid, if n <= 2 { 0 } else { 1 }, n);
  }
}

/// What the reactor's log shows while ours waits: nobody took the timer away, and at step 15 the waker was called.
proof fn what_the_reactor_did(n: int)
  requires
    5 <= n <= 15,
  ensures
    ({
      let l = reactor_b(n_b(n));
      &&& l.len() > 0 && l[0] == timer_set() && timer_not_deregistered_through(l, 0, l.len() as int)
      &&& n == 15 ==> timer_waker_called(l, 0)
    }),
{
  let l = reactor_b(n_b(n));
  let r = rounds_b(n_b(n));
  if n_b(n) >= 6 {
    reactor_log_rules(r);
    assert forall |i: int| 0 <= i < l.len() implies !crate::reactor::spec::log::is_succ_deregister_timer_at(l, i) by { plain_flags(l, i); }
    if n == 15 { assert(l[12] == timer_wake()); }
  }
}

proof fn the_task_log_fits(tid: TaskId, limits: Limits, n: int)
  requires
    n >= 0,
  ensures
    task_log_fits(timer_state(tid, limits, n), tid),
{
  let s = timer_state(tid, limits, n);
  when_it_is_idle(tid, limits, n);
  if 5 <= n <= 15 {
    its_owner(tid, limits, n);
    what_the_reactor_did(n);
    task_log_rules(first_poll());
    task_events(first_poll());
    assert(s.has_worker(1));
  }
}

proof fn the_timer_environment_is_ok(tid: TaskId, limits: Limits)
  requires
    enough_for_the_timer(limits),
  ensures
    environment_ok(timer_run(tid, limits), tid),
{
  hide(is_idle);
  hide(ticks_of_task);
  hide(polls_are_limited);
  hide(queues_are_limited);
  hide(task_log_fits);
  hide(timer_waker_called);
  hide(timer_not_deregistered_through);
  let run = timer_run(tid, limits);
  let (l, last) = (first_poll(), first_poll().len() - 1);
  task_log_rules(l);
  task_events(l);
  assert forall |i: int| 0 <= i < run.len() implies polls_are_limited(#[trigger] run[i], tid) && queues_are_limited(run[i], tid)
    && task_log_fits(run[i], tid) by {
    the_limits_hold(tid, limits, i);
    the_task_log_fits(tid, limits, i);
  }
  assert forall |i: int, j: int| #[trigger] is_idle_from(run, tid, i, j) implies
    5 <= i <= j <= 15 && run[i].tasks[tid] == l && run[j].tasks[tid] == l by {
    assert(is_idle(run[i], tid) && is_idle(run[j], tid));
    when_it_is_idle(tid, limits, i);
    when_it_is_idle(tid, limits, j);
  }
  assert(timers_behave(run, tid)) by {
    assert forall |i: int, j: int, t: int| #[trigger] is_idle_from(run, tid, i, j)
      && #[trigger] ul::waits_for_timer(run[i].tasks[tid], t, run[i].tasks[tid].len() - 1) implies ({
        let (w, r) = run[i].events[(tid, t)];
        let l = run[j].workers[w].reactor;
        ||| timer_waker_called(l, r)
        ||| timer_not_deregistered_through(l, r, l.len() as int)
              && (after_ticks(run, tid, i, j, run[0].limits.max_timer_ticks) && is_between_ticks(run[j].workers[w]) ==> saw_its_time(l, r))
      }) by {
      assert(t == 1);
      what_the_reactor_did(j);
      ticks_while_idle(tid, limits, i);
      ticks_while_idle(tid, limits, j);
      assert(run[j].workers[1].log.last() == event_b(tid, n_b(j) - 1));
    }
  }
  assert(sockets_behave(run, tid));
  assert(called_wakers_wake(run, tid)) by {
    assert forall |i: int, j: int| #[trigger] is_idle_from(run, tid, i, j) && waker_was_called(run[i], tid)
      implies !after_ticks(run, tid, i, j, 1) by {
      not_called_before(tid, limits, i);
    }
  }
  assert(somebody_wakes_in_time(run, tid)) by {
    assert forall |i: int, j: int| #[trigger] is_idle_from(run, tid, i, j) implies !waits_only_elsewhere(run[i], tid) by {
      its_timer_is_at_its_owner(tid, limits, i);
    }
  }
}

proof fn its_timer_is_at_its_owner(tid: TaskId, limits: Limits, n: int)
  requires
    5 <= n <= 15,
  ensures
    is_at_owner(timer_state(tid, limits, n), tid, 1),
    crate::composed::spec::alignment::waits_since(first_poll(), 1),
{
  its_owner(tid, limits, n);
  task_events(first_poll());
  reveal_with_fuel(ul::find_last_poll_begin, 4);
  assert(ul::in_current_poll_cycle(first_poll(), 1, 2));
  assert(timer_state(tid, limits, n).has_worker(1));
}

/// Before step 15 the waker was not called.
proof fn not_called_before(tid: TaskId, limits: Limits, i: int)
  requires
    5 <= i <= 15,
  ensures
    waker_was_called(timer_state(tid, limits, i), tid) ==> i == 15,
{
  let k = n_b(i);
  let l = reactor_b(k);
  task_events(first_poll());
  if i < 15 && k >= 6 { reactor_log_rules(rounds_b(k)); }
  if i < 15 {
    assert forall |w: int| 0 <= w < l.len() implies !crate::reactor::spec::log::is_wake_task_at(l, w) by {
      if k >= 6 { plain_flags(l, w); assert(l[w] == l[w]); }
    }
  }
}

/// What it says: after m more ticks, at least m are counted.
pub proof fn each_tick_counts(tid: TaskId, limits: Limits, m: nat)
  requires
    limits.per_tick >= 1,
    m <= ticks_to_finish(limits),
  ensures
    ticks_of_task(timer_run(tid, limits), tid, 20 + 4 * m as int) >= m,
  decreases m,
{
  hide(keeps_the_rules);
  hide(owns);
  hide(has_one_owner);
  if m > 0 {
    let run = timer_run(tid, limits);
    each_tick_counts(tid, limits, (m - 1) as nat);
    it_is_a_run(tid, limits);
    its_owner(tid, limits, 0);
    let from = 16 + 4 * m as int;
    let j = from + 1;
    its_owner(tid, limits, j);
    assert(run[0].has_worker(1) && run[j] == timer_state(tid, limits, j) && run[j - 1] == timer_state(tid, limits, j - 1));
    assert(run[j].workers[1].log.last() == event_b(tid, 13 + 4 * m as int));
    assert(begins_at(run, 1, j));
    only_its_ticks_count(run, tid, 1, j);
    ticks_only_grow(run, tid, j, from + 4);
  }
}

// === The run ===

/// What it says: this run keeps to all that the theorem assumes, for any limits that are large enough. Ours is stolen at step 2, and waits for its
/// timer from step 5 to step 15. Then the reactor has called its waker. In the last state, `ticks_to_finish` ticks are counted.
pub proof fn the_assumptions_can_hold_with_a_timer(tid: TaskId, limits: Limits)
  requires
    enough_for_the_timer(limits),
  ensures
    ({
      let run = timer_run(tid, limits);
      &&& theorem_applies(run, tid)
      &&& does(run[2], run[3], Step::Steals { thief: 1, victim: 0, n: 1 }) && owns(run[2].workers[0], tid) && owns(run[3].workers[1], tid)
      &&& is_idle_from(run, tid, 5, 15) && ul::waits_for_timer(run[5].tasks[tid], 1, 2) && waker_was_called(run[15], tid)
      &&& ticks_of_task(run, tid, run.len() - 1) >= ticks_to_finish(limits)
      &&& is_finished(run.last(), tid)
    }),
{
  hide(keeps_the_rules);
  hide(environment_ok);
  hide(does);
  hide(owns);
  hide(is_idle);
  hide(has_one_owner);
  let run = timer_run(tid, limits);
  it_is_a_run(tid, limits);
  the_timer_environment_is_ok(tid, limits);
  its_owner(tid, limits, 0);
  its_owner(tid, limits, 2);
  its_owner(tid, limits, 3);
  this_step_is_allowed(tid, limits, 2);
  when_it_is_idle(tid, limits, 0);
  when_it_is_idle(tid, limits, run.len() - 1);
  assert forall |k: int| 5 <= k <= 15 implies is_idle(#[trigger] run[k], tid) by { when_it_is_idle(tid, limits, k); }
  task_events(first_poll());
  what_the_reactor_did(15);
  reveal_with_fuel(ul::find_last_poll_begin, 4);
  assert(ul::in_current_poll_cycle(first_poll(), 1, 2));
  assert(ul::waits_for_timer(run[15].tasks[tid], 1, 2));
  its_timer_is_at_its_owner(tid, limits, 15);
  each_tick_counts(tid, limits, ticks_to_finish(limits));
}

}
