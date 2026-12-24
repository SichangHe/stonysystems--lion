use vstd::prelude::*;
use crate::composed::proof::example_run::{joined, nothing_there, sleeps, tick_begins, tick_ends};
use crate::composed::spec::{assumptions::count_polls_for_tid, runtime::copied, types::TaskId};
use crate::executor::invariants::{
  executor_action_safety_inv, fifo_task_selection::*, tick_has_all_turns::*, tick_has_park, valid_task_polling::*,
};
use crate::executor::spec::events::*;
use crate::executor::spec::log::*;
use crate::executor::spec::types::{PollResult, TaskView};
use crate::framework::action_safety::*;
use crate::reactor::invariants::reactor_inv;
use crate::stealing::proof::{one_step::*, one_tick::last_begin_is, run_facts::*};
use crate::stealing::spec::{assumptions::*, state::*, steps::*, theorem::*};
use lion_executor_spec::fifo_queue::{just_stolen, queue_after};

// A whole run in which ours is stolen, that keeps to everything that the theorem assumes, and in which the owner of ours begins
// `ticks_to_finish` ticks. So the assumptions do not contradict each other.
//
// Two tasks wait at worker 0, ours in front.
//   Worker 0 polls ours, which yields, so ours goes to the back. Then worker 0 polls the other one.
//   Meanwhile worker 1 finds its queue empty, steals ours, and polls it. Ours is finished.
//   From then on, both workers find nothing in each tick. Worker 1 stays the owner of ours, so its ticks count.
// NOT TRIED HERE: what we assume of timers, sockets and other tasks, as ours never waits for them. The logs of the reactors are empty.
// `example_run_with_a_timer.rs` has a run with a timer.

verus! {

// === The logs ===

/// The other task.
pub open spec fn other(tid: TaskId) -> TaskId { tid + 1 }

pub open spec fn poll_of(tid: TaskId, result: PollResult<()>, consumed: nat) -> ExecutorEvent {
  ExecutorEvent::Outbound(OutboundCall::PollTask { task_id: tid, task: Some(TaskView { id: tid }), result, consumed })
}

/// Event k of a tick that finds nothing.
pub open spec fn of_an_empty_tick(k: int) -> ExecutorEvent {
  if k == 0 { tick_begins() } else if k == 1 { nothing_there() } else if k == 2 { sleeps() } else { tick_ends() }
}

/// All that ever happens to the queue of worker 0.
pub open spec fn queue_0(tid: TaskId) -> Seq<QueueEvent> {
  seq![joined(tid, How::Spawned), joined(other(tid), How::Spawned), joined(tid, How::Woken),
    QueueEvent::StolenBy { ids: seq![tid], thief: 1 }]
}

/// All that ever happens to the queue of worker 1.
pub open spec fn queue_1(tid: TaskId) -> Seq<QueueEvent> {
  seq![QueueEvent::StolenFrom { first: tid, rest: Seq::empty(), victim: 0 }]
}

/// Event i in the log of worker 0.
pub open spec fn event_0(tid: TaskId, i: int) -> ExecutorEvent {
  if i == 0 { tick_begins() }
  else if i == 1 { ExecutorEvent::Queue(queue_0(tid)[0]) }
  else if i == 2 { ExecutorEvent::Queue(queue_0(tid)[1]) }
  else if i == 3 { poll_of(tid, PollResult::Pending, 1) }
  else if i == 4 { ExecutorEvent::Queue(queue_0(tid)[2]) }
  else if i == 5 { poll_of(other(tid), PollResult::Ready(()), 1) }
  else if i == 6 { ExecutorEvent::Queue(queue_0(tid)[3]) }
  else if i == 7 { nothing_there() }
  else if i == 8 { sleeps() }
  else if i == 9 { tick_ends() }
  else { of_an_empty_tick((i - 10) % 4) }
}

/// Event i in the log of worker 1.
pub open spec fn event_1(tid: TaskId, i: int) -> ExecutorEvent {
  if i == 0 { tick_begins() }
  else if i == 1 { nothing_there() }
  else if i == 2 { ExecutorEvent::Queue(queue_1(tid)[0]) }
  else if i == 3 { poll_of(tid, PollResult::Ready(()), 0) }
  else if i == 4 { nothing_there() }
  else if i == 5 { sleeps() }
  else if i == 6 { tick_ends() }
  else { of_an_empty_tick((i - 7) % 4) }
}

pub open spec fn log_0(tid: TaskId, k: nat) -> Log { Seq::new(k, |i: int| event_0(tid, i)) }

pub open spec fn log_1(tid: TaskId, k: nat) -> Log { Seq::new(k, |i: int| event_1(tid, i)) }

/// How many events worker 0 has logged after n steps.
pub open spec fn n_0(n: int) -> nat {
  if n <= 3 { n as nat }
  else if n <= 5 { 3 }
  else if n == 6 { 4 }
  else if n <= 13 { 5 }
  else if n <= 18 { (n - 8) as nat }
  else if n <= 21 { 10 }
  else { (10 + 4 * ((n - 21) / 8) + if (n - 21) % 8 < 4 { (n - 21) % 8 } else { 4 }) as nat }
}

pub open spec fn n_1(n: int) -> nat {
  if n <= 8 { 0 }
  else if n <= 10 { (n - 8) as nat }
  else if n == 11 { 2 }
  else if n == 12 { 3 }
  else if n <= 18 { 4 }
  else if n <= 21 { (n - 14) as nat }
  else { (7 + 4 * ((n - 21) / 8) + if (n - 21) % 8 < 4 { 0 } else { (n - 21) % 8 - 4 }) as nat }
}

pub open spec fn worker_0(tid: TaskId, n: int) -> Worker {
  Worker {
    queue: queue_0(tid).take(if n <= 4 { 2 } else if n <= 10 { 3 } else { 4 }),
    log: log_0(tid, n_0(n)),
    reactor: Seq::empty(),
    taken: if 4 <= n <= 5 || 8 <= n <= 13 { 1 } else { 0 },
    carries: Seq::empty(),
  }
}

pub open spec fn worker_1(tid: TaskId, n: int) -> Worker {
  Worker {
    queue: queue_1(tid).take(if n <= 11 { 0 } else { 1 }),
    log: log_1(tid, n_1(n)),
    reactor: Seq::empty(),
    taken: 0,
    carries: if n == 11 { seq![tid] } else { Seq::empty() },
  }
}

/// The state after n steps.
pub open spec fn state_after(tid: TaskId, limits: Limits, n: int) -> RuntimeState {
  RuntimeState {
    workers: seq![worker_0(tid, n), worker_1(tid, n)], tasks: Map::empty(), events: Map::empty(), limits,
  }
}

pub open spec fn run_of(tid: TaskId, limits: Limits, len: nat) -> Run {
  Seq::new(len, |n: int| state_after(tid, limits, n))
}

pub open spec fn enough_for_the_run(limits: Limits) -> bool {
  limits.per_tick >= 1 && limits.max_local_q >= 2 && limits.max_polls >= 2
}

// === The logs keep the rules ===

pub open spec fn log_rules(l: Log, per_tick: nat) -> bool {
  executor_action_safety_inv(l) && action_safety_satisfied(tick_has_all_turns(per_tick), l)
}

/// Event i of the log keeps all rules.
pub open spec fn event_ok(l: Log, i: int, per_tick: nat) -> bool {
  let e = l[i];
  &&& is_poll_task(e) ==> poll_ok_at(l, i, get_poll_task_id(e), get_poll_consumed(e)) && (valid_task_polling().validity)(l, i)
  &&& is_stolen(e) ==> stolen_were_first(l, i)
  &&& is_theft(e) ==> found_empty_in_tick(l, i)
  &&& is_found_empty(e) ==> fifo_queue_at(l, i).len() == 0
  &&& is_tick_end(e) ==> tick_has_park::validity_fn(l, i) && finds_empty_between(l, find_last_tick_begin(l, i), i)
}

/// What it says: if all but the last event keep the rules, and the last does, too, then all do. Why: a rule looks only back.
pub proof fn one_more_keeps(l: Log, e: ExecutorEvent, per_tick: nat)
  requires
    log_rules(l, per_tick),
    event_ok(l.push(e), l.len() as int, per_tick),
  ensures
    log_rules(l.push(e), per_tick),
{
  let l2 = l.push(e);
  let n = l.len() as int;
  assert(l =~= l2.subrange(0, n));
  assert forall |i: int| 0 <= i < n implies l[i] == #[trigger] l2[i] by { }
  let fifo = fifo_task_selection();
  assert forall |i: int| #[trigger] (fifo.acceptance)(l2, i) implies (fifo.validity)(l2, i) by {
    if i < n {
      assert((fifo.acceptance)(l, i));
      assert((fifo.validity)(l, i));
      poll_ok_prefix(l, l2, i, get_poll_task_id(l[i]), get_poll_consumed(l[i]));
    }
  }
  let valid = valid_task_polling();
  assert forall |i: int| #[trigger] (valid.acceptance)(l2, i) implies (valid.validity)(l2, i) by {
    if i < n {
      assert((valid.acceptance)(l, i));
      assert((valid.validity)(l, i));
      let t = get_poll_task_id(l[i]);
      returned_ready_prefix(l, l2, i, t);
      let j = choose |j: int| #![trigger l[j]] 0 <= j < i && j < l.len() && (spawns(l[j], t) || brings(l[j], t));
      assert(l2[j] == l[j]);
    }
  }
  let finds = finds_what_waits();
  assert forall |i: int| #[trigger] (finds.acceptance)(l2, i) implies (finds.validity)(l2, i) by {
    if i < n { assert((finds.acceptance)(l, i));
      assert((finds.validity)(l, i)); fifo_queue_prefix_preserved(l, l2, i); }
  }
  let steals = thieves_take_the_first();
  assert forall |i: int| #[trigger] (steals.acceptance)(l2, i) implies (steals.validity)(l2, i) by {
    if i < n { assert((steals.acceptance)(l, i));
      assert((steals.validity)(l, i)); fifo_queue_prefix_preserved(l, l2, i); }
  }
  let thefts = steals_when_empty();
  assert forall |i: int| #[trigger] (thefts.acceptance)(l2, i) implies (thefts.validity)(l2, i) by {
    if i < n {
      assert((thefts.acceptance)(l, i));
      assert((thefts.validity)(l, i));
      let p = choose |p: int| 0 <= p < i && #[trigger] is_found_empty_at(l, p) && no_tick_begin_between(l, p, i);
      assert(is_found_empty_at(l2, p));
      assert forall |k: int| p < k <= i implies !is_tick_begin_at(l2, k) by { assert(!is_tick_begin_at(l, k)); }
    }
  }
  let parks = tick_has_park::tick_has_park();
  assert forall |i: int| #[trigger] (parks.acceptance)(l2, i) implies (parks.validity)(l2, i) by {
    if i < n {
      assert((parks.acceptance)(l, i));
      assert((parks.validity)(l, i));
      let p = choose |p: int| #![auto] 0 <= p < i && is_park_at(l, p) && no_tick_begin_between(l, p, i);
      assert(is_park_at(l2, p));
      assert forall |k: int| p < k <= i implies !is_tick_begin_at(l2, k) by { assert(!is_tick_begin_at(l, k)); }
    }
  }
  let turns = tick_has_all_turns(per_tick);
  assert forall |i: int| #[trigger] (turns.acceptance)(l2, i) implies (turns.validity)(l2, i) by {
    if i < n {
      assert((turns.acceptance)(l, i));
      assert((turns.validity)(l, i));
      crate::composed::proof::example_run::last_begin_prefix(l, l2, i);
      let begin = find_last_tick_begin(l, i);
      if finds_empty_between(l, begin, i) {
        let p = choose |p: int| begin <= p < i && #[trigger] is_found_empty_at(l, p);
        assert(is_found_empty_at(l2, p));
      } else {
        no_begin_no_polls(l, l2, begin, i);
      }
    }
  }
}

proof fn no_begin_no_polls(l: Log, l2: Log, start: int, end: int)
  requires
    end <= l.len() <= l2.len(),
    forall |i: int| 0 <= i < l.len() ==> l[i] == #[trigger] l2[i],
  ensures
    count_poll_tasks_in_range(l2, start, end) == count_poll_tasks_in_range(l, start, end),
  decreases end - start,
{
  if start < end { no_begin_no_polls(l, l2, start + 1, end); no_begin_no_polls(l, l2, start, end - 1); }
}

pub proof fn the_empty_log(per_tick: nat)
  ensures
    log_rules(Seq::empty(), per_tick),
{
}

/// The queue of worker 0 as its log shows it after k events.
spec fn shown_0(tid: TaskId, k: nat) -> Seq<TaskId> {
  if k <= 1 { seq![] }
  else if k == 2 { seq![tid] }
  else if k == 3 { seq![tid, other(tid)] }
  else if k == 4 { seq![other(tid)] }
  else if k == 5 { seq![other(tid), tid] }
  else if k == 6 { seq![tid] }
  else { seq![] }
}

/// How many events of its queue worker 0 has copied after k events.
spec fn seen_0(k: nat) -> int {
  if k <= 1 { 0 } else if k == 2 { 1 } else if k <= 4 { 2 } else if k <= 6 { 3 } else { 4 }
}

proof fn log_0_facts(tid: TaskId, k: nat, per_tick: nat)
  ensures
    log_rules(log_0(tid, k), per_tick),
    fifo_queue_at(log_0(tid, k), k as int) == shown_0(tid, k),
    copied(log_0(tid, k)) == queue_0(tid).take(seen_0(k)),
  decreases k,
{
  let l = log_0(tid, k);
  if k == 0 {
    assert(l =~= Seq::empty());
    the_empty_log(per_tick);
    assert(copied(l) =~= queue_0(tid).take(0));
  } else {
    let before = (k - 1) as nat;
    let (a, e) = (log_0(tid, before), event_0(tid, k - 1));
    log_0_facts(tid, before, per_tick);
    assert(l =~= a.push(e));
    one_more_event(a, e);
    assert(fifo_queue_at(l, k as int) =~= shown_0(tid, k));
    assert(copied(l) =~= queue_0(tid).take(seen_0(k)));
    let i = k - 1;
    assert(a =~= l.subrange(0, i));
    fifo_queue_prefix_preserved(a, l, i);
    assert(event_ok(l, i, per_tick)) by {
      if k == 4 || k == 6 {
        assert(l[1] == event_0(tid, 1) && l[2] == event_0(tid, 2) && l[i] == e);
        assert(spawns(l[1], tid) && spawns(l[2], other(tid)));
        assert(!tid_returned_ready_before(l, i, get_poll_task_id(e))) by {
          assert forall |j: int| 0 <= j < i implies !(is_poll_task(#[trigger] l[j])
            && get_poll_result(l[j]) == PollResult::<()>::Ready(())) by { assert(l[j] == event_0(tid, j)); }
        }
        assert(tid_was_spawned_before(l, i, get_poll_task_id(e)));
      } else if k == 7 {
        assert(seq![tid] =~= shown_0(tid, 6).subrange(0, 1));
      } else if is_tick_end(e) {
        let begin = if k == 10 { 0 } else { i - 3 };
        an_empty_tick_ends(l, begin, i);
      }
    }
    one_more_keeps(a, e, per_tick);
  }
}

/// A tick that ends right after it found nothing and slept.
pub proof fn an_empty_tick_ends(l: Log, begin: int, i: int)
  requires
    0 <= begin < i - 2 && i < l.len(),
    is_tick_begin(l[begin]),
    is_found_empty(l[i - 2]),
    is_park(l[i - 1]),
    is_tick_end(l[i]),
    forall |x: int| begin < x <= i ==> !is_tick_begin(#[trigger] l[x]),
  ensures
    tick_has_park::validity_fn(l, i) && finds_empty_between(l, find_last_tick_begin(l, i), i),
{
  last_begin_is(l, begin, i);
  assert(is_found_empty_at(l, i - 2));
  assert(is_park_at(l, i - 1) && no_tick_begin_between(l, i - 1, i));
}

proof fn log_1_facts(tid: TaskId, k: nat, per_tick: nat)
  ensures
    log_rules(log_1(tid, k), per_tick),
    fifo_queue_at(log_1(tid, k), k as int) == Seq::<TaskId>::empty(),
    copied(log_1(tid, k)) == queue_1(tid).take(if k <= 2 { 0 } else { 1 }),
  decreases k,
{
  let l = log_1(tid, k);
  if k == 0 {
    assert(l =~= Seq::empty());
    the_empty_log(per_tick);
    assert(copied(l) =~= queue_1(tid).take(0));
  } else {
    let before = (k - 1) as nat;
    let (a, e) = (log_1(tid, before), event_1(tid, k - 1));
    log_1_facts(tid, before, per_tick);
    assert(l =~= a.push(e));
    one_more_event(a, e);
    assert(fifo_queue_at(l, k as int) =~= Seq::<TaskId>::empty());
    assert(copied(l) =~= queue_1(tid).take(if k <= 2 { 0 } else { 1 }));
    let i = k - 1;
    assert(a =~= l.subrange(0, i));
    fifo_queue_prefix_preserved(a, l, i);
    assert(event_ok(l, i, per_tick)) by {
      if k == 3 {
        assert(is_found_empty_at(l, 1) && no_tick_begin_between(l, 1, 2));
      } else if k == 4 {
        assert(l[2] == event_1(tid, 2));
        assert(just_stolen(l, 3, tid) && brings(l[2], tid));
        assert(tid_was_spawned_before(l, 3, tid));
        assert forall |j: int| 0 <= j < 3 implies !is_poll_task(#[trigger] l[j]) by { assert(l[j] == event_1(tid, j)); }
      } else if is_tick_end(e) {
        an_empty_tick_ends(l, if k == 7 { 0 } else { i - 3 }, i);
      }
    }
    one_more_keeps(a, e, per_tick);
  }
}

// === The states ===

pub proof fn an_empty_reactor_log()
  ensures
    reactor_inv(Seq::empty()),
{
}

/// The queue of worker 0 after n steps.
spec fn waiting_0(tid: TaskId, n: int) -> Seq<TaskId> {
  if n <= 3 { seq![tid, other(tid)] }
  else if n == 4 { seq![other(tid)] }
  else if n <= 7 { seq![other(tid), tid] }
  else if n <= 10 { seq![tid] }
  else { seq![] }
}

proof fn workers_are_ok(tid: TaskId, n: int, per_tick: nat)
  requires
    n >= 0,
  ensures
    worker_ok(worker_0(tid, n), per_tick),
    worker_ok(worker_1(tid, n), per_tick),
    waiting(worker_0(tid, n)) == waiting_0(tid, n),
    waiting(worker_1(tid, n)) == Seq::<TaskId>::empty(),
{
  let (a, b) = (worker_0(tid, n), worker_1(tid, n));
  log_0_facts(tid, n_0(n), per_tick);
  log_1_facts(tid, n_1(n), per_tick);
  an_empty_reactor_log();
  reveal_with_fuel(after_all, 4);
  assert(waiting(a) =~= waiting_0(tid, n));
  assert(waiting(b) =~= Seq::<TaskId>::empty());
  if n == 11 { assert(is_found_empty_at(b.log, 1)); assert(may_steal(b.log)); }
}

/// The step after state n.
spec fn step_after(tid: TaskId, n: int) -> Step {
  if n == 1 || n == 2 || n == 6 || n == 14 { Step::Copies { w: 0 } }
  else if n == 3 || n == 7 { Step::Takes { w: 0, n: 1 } }
  else if n == 4 { Step::Joins { w: 0, task: Joined { id: tid, how: How::Woken } } }
  else if n == 10 { Step::Steals { thief: 1, victim: 0, n: 1 } }
  else if n == 11 { Step::PutsDown { thief: 1, victim: 0 } }
  else if n_0(n + 1) > n_0(n) { Step::Logs { w: 0, e: event_0(tid, n_0(n) as int) } }
  else { Step::Logs { w: 1, e: event_1(tid, n_1(n) as int) } }
}

proof fn each_step_is_allowed(tid: TaskId, limits: Limits, n: int)
  requires
    n >= 0,
    limits.per_tick >= 1,
  ensures
    one_step(state_after(tid, limits, n), state_after(tid, limits, n + 1)),
{
  let (s, s2) = (state_after(tid, limits, n), state_after(tid, limits, n + 1));
  let (a, b, a2, b2) = (s.workers[0], s.workers[1], s2.workers[0], s2.workers[1]);
  workers_are_ok(tid, n, limits.per_tick);
  log_0_facts(tid, n_0(n), limits.per_tick);
  log_1_facts(tid, n_1(n), limits.per_tick);
  let step = step_after(tid, n);
  assert(only_grows(s, s2)) by {
    assert forall |w: WorkerId| #[trigger] s.has_worker(w) implies s.workers[w].reactor.is_prefix_of(s2.workers[w].reactor) by { }
  }
  if n_0(n + 1) == n_0(n) + 1 { assert(a2.log =~= a.log.push(event_0(tid, n_0(n) as int))); }
  if n_1(n + 1) == n_1(n) + 1 { assert(b2.log =~= b.log.push(event_1(tid, n_1(n) as int))); }
  assert(n_0(n + 1) == n_0(n) || n_0(n + 1) == n_0(n) + 1);
  assert(n_1(n + 1) == n_1(n) || n_1(n + 1) == n_1(n) + 1);
  assert(does(s, s2, step)) by {
    if n == 3 || n == 7 { nothing_is_new(a); }
    who_owns_ours(tid, limits, n);
    if n == 4 { assert(a2.queue =~= a.queue.push(joined(tid, How::Woken))); }
    if n == 10 {
      the_steal(tid, limits);
    }
    if n == 11 {
      assert(b.carries.skip(1) =~= Seq::empty());
      assert(b2.queue =~= b.queue.push(queue_1(tid)[0]));
      assert(b2.carries =~= Seq::empty());
    }
  }
}

/// What it says: ours is somewhere until it is finished, so it is never idle. And it is polled once before.
proof fn ours_is_never_idle(tid: TaskId, limits: Limits, n: int)
  requires
    n >= 0,
    enough_for_the_run(limits),
  ensures
    n <= 12 ==> is_somewhere(state_after(tid, limits, n), tid) && n_polls(state_after(tid, limits, n), tid) <= 1,
    n >= 13 ==> is_finished(state_after(tid, limits, n), tid),
    queues_are_limited(state_after(tid, limits, n), tid),
{
  let s = state_after(tid, limits, n);
  workers_are_ok(tid, n, limits.per_tick);
  let (a, b) = (s.workers[0], s.workers[1]);
  assert(s.has_worker(0) && s.has_worker(1));
  who_owns_ours(tid, limits, n);
  if n >= 13 {
    assert(n_1(n) >= 4);
    assert(b.log[3] == event_1(tid, 3));
    assert(is_poll_ready_for_id_at(s.workers[1].log, 3, tid));
  } else {
    if n <= 3 { assert(waiting(a)[0] == tid); }
    else if n == 4 { log_0_facts(tid, 3, limits.per_tick); assert(fifo_queue_at(a.log, 3)[0] == tid); assert(has_in_hand(a, tid)); }
    else if n <= 7 { assert(waiting(a)[1] == tid); }
    else if n <= 10 { assert(waiting(a)[0] == tid); }
    else if n == 11 { assert(b.carries[0] == tid); }
    else { assert(b.log.last() == event_1(tid, 2)); assert(has_in_hand(b, tid)); }
    polls_of_ours(tid, n_0(n), n_1(n));
    reveal_with_fuel(n_polls_on, 3);
  }
}

proof fn polls_of_ours(tid: TaskId, k: nat, m: nat)
  ensures
    k <= 5 ==> count_polls_for_tid(log_0(tid, k), tid) <= 1,
    k <= 3 ==> count_polls_for_tid(log_0(tid, k), tid) == 0,
    m <= 3 ==> count_polls_for_tid(log_1(tid, m), tid) == 0,
  decreases k + m,
{
  if 0 < k <= 5 {
    polls_of_ours(tid, (k - 1) as nat, 0);
    assert(log_0(tid, k).subrange(0, k - 1) =~= log_0(tid, (k - 1) as nat));
  }
  if 0 < m <= 3 {
    polls_of_ours(tid, 0, (m - 1) as nat);
    assert(log_1(tid, m).subrange(0, m - 1) =~= log_1(tid, (m - 1) as nat));
  }
}

// === The run ===

/// Steps 0 to 20 are the first ticks. Then come rounds of 8 steps, in which each worker does a tick.
pub open spec fn n_states(limits: Limits) -> nat { 22 + 8 * ticks_to_finish(limits) }

pub open spec fn example_run(tid: TaskId, limits: Limits) -> Run { run_of(tid, limits, n_states(limits)) }

proof fn it_keeps_the_rules(tid: TaskId, limits: Limits)
  requires
    limits.per_tick >= 1,
  ensures
    keeps_the_rules(example_run(tid, limits)),
{
  hide(worker_ok);
  hide(one_step);
  let run = example_run(tid, limits);
  assert(run[0] == state_after(tid, limits, 0));
  assert forall |i: int, w: WorkerId| 0 <= i < run.len() && #[trigger] run[i].has_worker(w)
    implies worker_ok(run[i].workers[w], run[0].limits.per_tick) by {
    workers_are_ok(tid, i, limits.per_tick);
    assert(w == 0 || w == 1);
  }
  assert forall |i: int| #![trigger run[i]] 0 <= i < run.len() - 1 implies one_step(run[i], run[i + 1]) by {
    each_step_is_allowed(tid, limits, i);
  }
}

/// Worker 0 owns ours until the steal, and worker 1 from then on.
proof fn who_owns_ours(tid: TaskId, limits: Limits, n: int)
  requires
    n >= 0,
  ensures
    owns(worker_0(tid, n), tid) <==> n <= 10,
    owns(worker_1(tid, n), tid) <==> n >= 11,
    has_one_owner(state_after(tid, limits, n), tid),
{
  reveal_with_fuel(came_to_stay, 5);
  let s = state_after(tid, limits, n);
  let (a, b) = (worker_0(tid, n), worker_1(tid, n));
  let q = queue_0(tid);
  assert(q.take(4).drop_last() =~= q.take(3));
  assert(q.take(3).drop_last() =~= q.take(2));
  assert(q.take(2).drop_last() =~= q.take(1));
  assert(q.take(1).drop_last() =~= q.take(0));
  assert(seq![tid][0] == tid);
  assert(came_to_stay(q.take(2), tid) && came_to_stay(q.take(3), tid) && !came_to_stay(q.take(4), tid));
  assert(queue_1(tid).take(1).last() == queue_1(tid)[0]);
  if n == 11 { assert(b.carries[0] == tid); }
  assert(s.has_worker(0) && s.has_worker(1));
}

/// What it says: after m rounds, at least m ticks are counted. Why: in each round, worker 1 begins a tick, and it owns ours.
proof fn each_round_counts(tid: TaskId, limits: Limits, m: nat)
  requires
    limits.per_tick >= 1,
    m <= ticks_to_finish(limits),
  ensures
    ticks_of_task(example_run(tid, limits), tid, 21 + 8 * m as int) >= m,
  decreases m,
{
  hide(keeps_the_rules);
  hide(owns);
  hide(has_one_owner);
  if m > 0 {
    let run = example_run(tid, limits);
    let before = (m - 1) as nat;
    each_round_counts(tid, limits, before);
    it_keeps_the_rules(tid, limits);
    who_owns_ours(tid, limits, 0);
    let from = 21 + 8 * before as int;
    let j = from + 5;
    who_owns_ours(tid, limits, j);
    assert(run[0].has_worker(1) && run[j] == state_after(tid, limits, j) && run[j - 1] == state_after(tid, limits, j - 1));
    assert(n_1(j) == 8 + 4 * before && n_1(j - 1) == 7 + 4 * before);
    assert(run[j].workers[1].log.last() == event_1(tid, 7 + 4 * before as int));
    assert(begins_at(run, 1, j));
    only_its_ticks_count(run, tid, 1, j);
    ticks_only_grow(run, tid, from, j - 1);
    ticks_only_grow(run, tid, j, from + 8);
  }
}

proof fn the_environment_is_ok(tid: TaskId, limits: Limits)
  requires
    enough_for_the_run(limits),
  ensures
    environment_ok(example_run(tid, limits), tid),
{
  let run = example_run(tid, limits);
  assert forall |i: int| 0 <= i < run.len() implies !is_idle(#[trigger] run[i], tid) && polls_are_limited(run[i], tid)
    && queues_are_limited(run[i], tid) by { ours_is_never_idle(tid, limits, i); }
  assert forall |i: int, j: int| !#[trigger] is_idle_from(run, tid, i, j) by {
    if is_idle_from(run, tid, i, j) { assert(is_idle(run[i], tid)); }
  }
}

proof fn the_steal(tid: TaskId, limits: Limits)
  ensures
    does(state_after(tid, limits, 10), state_after(tid, limits, 11), Step::Steals { thief: 1, victim: 0, n: 1 }),
{
  let (s, s2) = (state_after(tid, limits, 10), state_after(tid, limits, 11));
  let (a, b) = (s.workers[0], s.workers[1]);
  workers_are_ok(tid, 10, 1);
  log_0_facts(tid, 5, 1);
  who_owns_ours(tid, limits, 10);
  assert(waiting(a).take(1) =~= seq![tid]);
  assert(s2.workers[0].queue =~= a.queue.push(QueueEvent::StolenBy { ids: seq![tid], thief: 1 }));
  assert(is_found_empty_at(b.log, 1));
  assert(may_steal(b.log));
  assert(a.log.last() == event_0(tid, 4));
  assert(may_be_stolen(a, tid));
}

/// What it says: this run keeps to all that the theorem assumes, for any limits that are large enough. At step 10, worker 1 steals ours. In the
/// last state, `ticks_to_finish` ticks are counted. So the theorem is not empty.
pub proof fn the_assumptions_can_hold(tid: TaskId, limits: Limits)
  requires
    enough_for_the_run(limits),
  ensures
    ({
      let run = example_run(tid, limits);
      &&& theorem_applies(run, tid)
      &&& does(run[10], run[11], Step::Steals { thief: 1, victim: 0, n: 1 })
      &&& owns(run[10].workers[0], tid) && owns(run[11].workers[1], tid)
      &&& ticks_of_task(run, tid, run.len() - 1) >= ticks_to_finish(limits)
      &&& is_finished(run.last(), tid)
    }),
{
  hide(keeps_the_rules);
  hide(environment_ok);
  hide(does);
  hide(owns);
  let run = example_run(tid, limits);
  it_keeps_the_rules(tid, limits);
  the_environment_is_ok(tid, limits);
  who_owns_ours(tid, limits, 0);
  who_owns_ours(tid, limits, 10);
  who_owns_ours(tid, limits, 11);
  ours_is_never_idle(tid, limits, 0);
  ours_is_never_idle(tid, limits, run.len() - 1);
  each_round_counts(tid, limits, ticks_to_finish(limits));
  the_steal(tid, limits);
}

}
