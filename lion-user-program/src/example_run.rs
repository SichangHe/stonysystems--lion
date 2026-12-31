use crate::{cache, finishes::*, program::*};
use lion_liveness::composed::proof::example_run::{joined, nothing_there, reactor_after, reactor_log_grows, reactor_log_ok, reactor_log_rules, sleeps, tick_begins, tick_ends, clock_shows, no_events};
use lion_liveness::composed::spec::{assumptions::count_polls_for_tid, runtime::copied, state::*, types::TaskId};
use lion_liveness::executor::invariants::{fifo_task_selection::*, tick_has_all_turns::*, valid_task_polling::*};
use lion_liveness::executor::spec::events::*;
use lion_liveness::executor::spec::log::*;
use lion_liveness::executor::spec::types::PollResult;
use lion_liveness::framework::action_safety::*;
use lion_liveness::in_time::{assumptions::*, code::*, program::*, program_proof::theorem_applies_to_a_receiver, state::*, theorem::*};
use lion_liveness::reactor::{invariants::reactor_inv, spec::{events as re, log as rl}};
use lion_liveness::stealing::proof::{example_run::{an_empty_tick_ends, event_ok, log_rules, one_more_keeps, poll_of, the_empty_log}, one_step::*, one_tick::last_begin_is};
use lion_liveness::stealing::spec::{assumptions::*, state::*, steps::*};
use lion_liveness::utilities::invariants::wakeup_guarantee::*;
use lion_liveness::utilities::spec::{events as ue, events::{UID, UtilityEvent}, log as ul};
use vstd::prelude::*;

// A WHOLE RUN OF THIS PROGRAM that meets all conditions at once. So they do not contradict each other.
//
// One worker, 2 ticks. In the first, it polls task 2, which waits. Only then is task 1 spawned, as may happen in the real program. The worker
// polls task 1, which sends, and this wakes task 2. Then it polls task 2 again, which receives. Then it finds nothing and sleeps. The second
// tick finds nothing.
// NOT TRIED: 2 workers, a steal, a receiver that is gone. The run is shorter than `max_tick_time`, so it does not test the limits.

verus! {

pub open spec fn t1() -> TaskId { 1 }

pub open spec fn t2() -> TaskId { 2 }

// === The logs of the worker ===

pub open spec fn the_queue() -> Seq<QueueEvent> {
  seq![joined(t2(), How::Spawned), joined(t1(), How::Spawned), joined(t2(), How::Woken)]
}

pub open spec fn event(i: int) -> ExecutorEvent {
  if i == 0 || i == 10 { tick_begins() }
  else if i == 1 { ExecutorEvent::Queue(the_queue()[0]) }
  else if i == 2 { poll_of(t2(), PollResult::Pending, 1) }
  else if i == 3 { ExecutorEvent::Queue(the_queue()[1]) }
  else if i == 4 { poll_of(t1(), PollResult::Ready(()), 1) }
  else if i == 5 { ExecutorEvent::Queue(the_queue()[2]) }
  else if i == 6 { poll_of(t2(), PollResult::Ready(()), 1) }
  else if i == 7 || i == 11 { nothing_there() }
  else if i == 8 || i == 12 { sleeps() }
  else { tick_ends() }
}

pub open spec fn log(k: nat) -> Log { Seq::new(k, |i: int| event(i)) }

/// How many events it has logged after n steps. The other steps are: 2, 6 and 10, it takes a task for its poll; 4, task 1 is spawned; 7, task 2 is woken.
pub open spec fn n_logged(n: int) -> nat {
  if n <= 2 { n as nat } else if n == 3 { 2 } else if n <= 5 { 3 } else if n <= 8 { 4 } else if n == 9 { 5 } else if n <= 11 { 6 } else { (n - 5) as nat }
}

/// The reactor looks at the clock and asks the system while the worker sleeps.
pub open spec fn n_rounds(k: nat) -> nat {
  if k <= 8 { 0 } else if k <= 12 { 1 } else { 2 }
}

pub open spec fn worker(n: int) -> Worker {
  Worker {
    queue: the_queue().take(if n <= 4 { 1 } else if n <= 7 { 2 } else { 3 }),
    log: log(n_logged(n)),
    reactor: reactor_after(n_rounds(n_logged(n))),
    taken: if n == 3 || n == 7 || n == 8 || n == 11 { 1 } else { 0 },
    carries: Seq::empty(),
  }
}

// === The logs of the tasks ===

pub open spec fn begins() -> UtilityEvent { UtilityEvent::Inbound(ue::InboundCall::Poll { result: None }) }

pub open spec fn ends(r: ue::PollResult) -> UtilityEvent { UtilityEvent::Inbound(ue::InboundCall::Poll { result: Some(r) }) }

pub open spec fn whole_1(c: UID, input: u64) -> ul::Log {
  seq![
    begins(),
    UtilityEvent::NonRuntime(cache::written(cache::Event::Missed { key: input })),
    UtilityEvent::NonRuntime(written(Event::Computed { input, answer: (2 * input) as u64 })),
    sent(c),
    ends(ue::PollResult::Ready),
  ]
}

pub open spec fn whole_2(c: UID) -> ul::Log {
  seq![
    begins(), waits_for_channel(c), ends(ue::PollResult::Pending),
    begins(), received(c), ends(ue::PollResult::Ready),
  ]
}

pub open spec fn len_1(n: int) -> int { if n <= 7 { 0 } else if n == 8 { 4 } else { 5 } }

pub open spec fn len_2(n: int) -> int { if n <= 3 { 0 } else if n <= 11 { 3 } else { 6 } }

pub open spec fn moment(c: UID, input: u64, limits: Limits, n: int) -> Moment {
  Moment {
    state: RuntimeState {
      workers: seq![worker(n)],
      tasks: map![t1() => whole_1(c, input).take(len_1(n)), t2() => whole_2(c).take(len_2(n))],
      events: Map::empty(),
      limits,
    },
    time: n as nat,
    sockets: Seq::empty(),
    calls: if n <= 7 { Seq::empty() } else { seq![t2()] },
    settled: if n <= 7 { Set::empty() } else { set![c] },
  }
}

pub open spec fn the_run(c: UID, input: u64, limits: Limits) -> TimedRun {
  Seq::new(20, |n: int| moment(c, input, limits, n))
}

pub open spec fn enough(limits: Limits, times: TimeLimits) -> bool {
  limits.per_tick >= 1 && limits.max_local_q >= 2 && limits.max_polls == 2 && times.max_tick_time >= 20
}

// === The worker keeps the rules ===

/// The queue as the log shows it after k events.
spec fn shown(k: nat) -> Seq<TaskId> {
  if k == 2 { seq![t2()] } else if k == 4 { seq![t1()] } else if k == 6 { seq![t2()] } else { seq![] }
}

spec fn seen(k: nat) -> int {
  if k <= 1 { 0 } else if k <= 3 { 1 } else if k <= 5 { 2 } else { 3 }
}

proof fn log_facts(k: nat, per_tick: nat)
  requires k <= 14,
  ensures
    log_rules(log(k), per_tick),
    fifo_queue_at(log(k), k as int) == shown(k),
    copied(log(k)) == the_queue().take(seen(k)),
  decreases k,
{
  let l = log(k);
  if k == 0 {
    assert(l =~= Seq::empty());
    the_empty_log(per_tick);
    assert(copied(l) =~= the_queue().take(0));
  } else {
    let before = (k - 1) as nat;
    let (a, e) = (log(before), event(k - 1));
    log_facts(before, per_tick);
    assert(l =~= a.push(e));
    one_more_event(a, e);
    assert(fifo_queue_at(l, k as int) =~= shown(k));
    assert(copied(l) =~= the_queue().take(seen(k)));
    let i = k - 1;
    assert(a =~= l.subrange(0, i));
    fifo_queue_prefix_preserved(a, l, i);
    this_event_is_ok(k, per_tick);
    one_more_keeps(a, e, per_tick);
  }
}

proof fn this_event_is_ok(k: nat, per_tick: nat)
  requires
    1 <= k <= 14,
    fifo_queue_at(log(k), k - 1) == shown((k - 1) as nat),
  ensures
    event_ok(log(k), k - 1, per_tick),
{
  let l = log(k);
  let i = k - 1;
  let e = l[i];
  assert(e == event(i));
  if i == 2 || i == 4 || i == 6 {
    let tid = get_poll_task_id(e);
    assert(l[1] == event(1) && spawns(l[1], t2()));
    if i > 3 { assert(l[3] == event(3) && spawns(l[3], t1())); }
    assert(tid_was_spawned_before(l, i, tid));
    assert(!tid_returned_ready_before(l, i, tid)) by {
      assert forall |j: int| 0 <= j < i implies !(is_poll_task(#[trigger] l[j]) && get_poll_task_id(l[j]) == tid
        && get_poll_result(l[j]) == PollResult::<()>::Ready(())) by { assert(l[j] == event(j)); }
    }
  } else if i == 9 || i == 13 {
    let begin = if i == 9 { 0 } else { 10 };
    assert(l[i - 2] == event(i - 2) && l[i - 1] == event(i - 1) && l[begin] == event(begin));
    assert forall |x: int| begin < x <= i implies !is_tick_begin(#[trigger] l[x]) by { assert(l[x] == event(x)); }
    an_empty_tick_ends(l, begin, i);
  }
}

spec fn in_queue(n: int) -> Seq<TaskId> {
  if n <= 2 { seq![t2()] } else if 5 <= n <= 6 { seq![t1()] } else if 8 <= n <= 10 { seq![t2()] } else { seq![] }
}

proof fn worker_facts(n: int, per_tick: nat)
  requires 0 <= n <= 19,
  ensures
    worker_ok(worker(n), per_tick),
    waiting(worker(n)) == in_queue(n),
{
  let w = worker(n);
  let k = n_logged(n);
  log_facts(k, per_tick);
  reactor_log_rules(n_rounds(k));
  reveal_with_fuel(after_all, 4);
  let news = w.queue.skip(copied(w.log).len() as int);
  if n <= 1 {
    assert(news =~= seq![the_queue()[0]]);
  } else if n == 5 {
    assert(news =~= seq![the_queue()[1]]);
  } else if n == 8 || n == 9 {
    assert(news =~= seq![the_queue()[2]]);
  } else {
    assert(news =~= Seq::empty());
  }
  assert(waiting(w) =~= in_queue(n));
  if k > 0 { assert(w.log.last() == event(k - 1)); }
}

proof fn owner_facts(n: int)
  requires 0 <= n <= 19,
  ensures owns(worker(n), t1()) <==> n >= 5, owns(worker(n), t2()),
{
  reveal_with_fuel(came_to_stay, 4);
  let q = the_queue();
  assert(q.take(3).drop_last() =~= q.take(2));
  assert(q.take(2).drop_last() =~= q.take(1));
  assert(q.take(1).drop_last() =~= q.take(0));
}

pub open spec fn step(n: int) -> Step {
  if n == 2 || n == 6 || n == 10 { Step::Takes { w: 0, n: 1 } }
  else if n == 4 { Step::Joins { w: 0, task: Joined { id: t1(), how: How::Spawned } } }
  else if n == 7 { Step::Joins { w: 0, task: Joined { id: t2(), how: How::Woken } } }
  else if n == 1 || n == 5 || n == 9 { Step::Copies { w: 0 } }
  else { Step::Logs { w: 0, e: event(n_logged(n) as int) } }
}

proof fn step_is_allowed(c: UID, input: u64, limits: Limits, n: int)
  requires 0 <= n < 19, limits.per_tick >= 1,
  ensures one_step(moment(c, input, limits, n).state, moment(c, input, limits, n + 1).state),
{
  hide(worker_ok);
  hide(owns);
  hide(reactor_after);
  hide(written);
  hide(cache::written);
  let (s, s2) = (moment(c, input, limits, n).state, moment(c, input, limits, n + 1).state);
  let (a, a2) = (s.workers[0], s2.workers[0]);
  let k = n_logged(n);
  worker_facts(n, limits.per_tick);
  owner_facts(n);
  log_facts(k, limits.per_tick);
  if k > 0 { assert(a.log.last() == event(k - 1)); }
  if n_logged(n + 1) == k + 1 { assert(a2.log =~= a.log.push(event(k as int))); }
  assert(does(s, s2, step(n))) by {
    if n == 4 { assert(a2.queue =~= a.queue.push(joined(t1(), How::Spawned))); }
    if n == 7 { assert(a2.queue =~= a.queue.push(joined(t2(), How::Woken))); }
  }
  assert(only_grows(s, s2)) by {
    let (r, r2) = (n_rounds(k), n_rounds(n_logged(n + 1)));
    assert(a.reactor.is_prefix_of(a2.reactor)) by {
      if r2 == r + 1 {
        reveal(reactor_after);
        assert(reactor_after(r2).subrange(0, reactor_after(r).len() as int) =~= reactor_after(r));
      }
    }
    assert forall |w: WorkerId| #[trigger] s.has_worker(w) implies s.workers[w].reactor.is_prefix_of(s2.workers[w].reactor) by { }
  }
}

proof fn rules_hold(c: UID, input: u64, limits: Limits, s: int)
  requires limits.per_tick >= 1, 0 <= s < 20,
  ensures keeps_the_rules(states(later(the_run(c, input, limits), s))),
{
  hide(worker_ok);
  hide(one_step);
  let run = states(later(the_run(c, input, limits), s));
  assert forall |i: int, w: WorkerId| 0 <= i < run.len() && #[trigger] run[i].has_worker(w)
    implies worker_ok(run[i].workers[w], run[0].limits.per_tick) by { worker_facts(i + s, limits.per_tick); }
  assert forall |i: int| #![trigger run[i]] 0 <= i < run.len() - 1 implies one_step(run[i], run[i + 1]) by {
    step_is_allowed(c, input, limits, i + s);
  }
}

// === Where the tasks are ===

proof fn where_they_are(c: UID, input: u64, limits: Limits, n: int)
  requires 0 <= n <= 19,
  ensures
    ({
      let s = moment(c, input, limits, n).state;
      &&& (n >= 5 ==> has_one_owner(s, t1())) && has_one_owner(s, t2())
      &&& !is_idle(s, t1()) && (is_idle(s, t2()) <==> 4 <= n <= 7)
      &&& is_finished(s, t1()) <==> n >= 9
      &&& is_finished(s, t2()) <==> n >= 12
      &&& n == 0 ==> is_somewhere(s, t2())
      &&& n == 5 ==> is_somewhere(s, t1())
    }),
{
  hide(worker_ok);
  hide(owns);
  let s = moment(c, input, limits, n).state;
  let w = s.workers[0];
  let k = n_logged(n);
  worker_facts(n, 1);
  owner_facts(n);
  log_facts(k, 1);
  assert(s.has_worker(0));
  assert forall |i: int| 0 <= i < w.log.len() implies #[trigger] w.log[i] == event(i) by { }
  if n >= 9 { assert(is_poll_ready_for_id_at(s.workers[0].log, 4, t1())); }
  if n >= 12 { assert(is_poll_ready_for_id_at(s.workers[0].log, 6, t2())); }
  let shows = fifo_queue_at(w.log, w.log.len() as int);
  if n <= 2 || 8 <= n <= 10 { assert(in_queue(n)[0] == t2()); assert(has_task(w, t2())); }
  if n == 3 || n == 11 { assert(shows[0] == t2()); assert(has_in_hand(w, t2())); assert(has_task(w, t2())); }
  if 5 <= n <= 6 { assert(in_queue(n)[0] == t1()); assert(has_task(w, t1())); }
  if n == 7 || n == 8 { assert(shows[0] == t1()); assert(has_in_hand(w, t1())); assert(has_task(w, t1())); }
  if n <= 4 {
    assert(!was_polled(s, t1())) by {
      assert forall |v: WorkerId| #[trigger] s.has_worker(v) implies !has_poll_for_id(s.workers[v].log, t1()) by { assert(v == 0); }
    }
  }
  if 4 <= n <= 7 {
    assert(is_poll_task_for_id_at(w.log, 2, t2()) && w.log[2] == w.log[2]);
    assert(was_polled(s, t2()));
    assert(w.log.last() == event(k - 1));
    assert(!has_in_hand(w, t2()));
    assert(!has_task(w, t2()));
  }
}

proof fn polls_counted(k: nat)
  requires k <= 14,
  ensures
    count_polls_for_tid(log(k), t1()) == if k >= 5 { 1nat } else { 0 },
    count_polls_for_tid(log(k), t2()) == if k >= 7 { 2nat } else if k >= 3 { 1 } else { 0 },
  decreases k,
{
  if k > 0 {
    polls_counted((k - 1) as nat);
    assert(log(k).subrange(0, k - 1) =~= log((k - 1) as nat));
    assert(log(k)[k - 1] == event(k - 1));
  }
}

// === What the tasks log ===

proof fn begin_at(l: ul::Log, b: int, i: int)
  requires 0 <= b <= i < l.len(), ue::is_poll_begin(l[b]), forall |x: int| b < x <= i ==> !ue::is_poll_begin(#[trigger] l[x]),
  ensures ul::current_poll_start(l, i) == b,
  decreases i - b,
{
  if i > b { begin_at(l, b, i - 1); }
}

proof fn logs_of_tasks(c: UID, input: u64, limits: Limits, n: int)
  requires 0 <= n <= 19,
  ensures
    polls_fit(moment(c, input, limits, n).state, t1()),
    polls_fit(moment(c, input, limits, n).state, t2()),
{
  hide(written);
  hide(cache::written);
  let s = moment(c, input, limits, n).state;
  where_they_are(c, input, limits, n);
  polls_counted(n_logged(n));
  reveal_with_fuel(n_polls_on, 2);
  let (l1, l2) = (s.tasks[t1()], s.tasks[t2()]);
  assert(n_poll_ends(l1) == if n >= 9 { 1nat } else { 0 }) by {
    reveal_with_fuel(n_poll_ends, 6);
    if n >= 9 {
      let w = whole_1(c, input);
      assert(l1.drop_last() =~= w.take(4)); assert(w.take(4).drop_last() =~= w.take(3)); assert(w.take(3).drop_last() =~= w.take(2));
      assert(w.take(2).drop_last() =~= w.take(1)); assert(w.take(1).drop_last() =~= w.take(0));
    } else if n == 8 {
      let w = whole_1(c, input);
      assert(w.take(4).drop_last() =~= w.take(3)); assert(w.take(3).drop_last() =~= w.take(2));
      assert(w.take(2).drop_last() =~= w.take(1)); assert(w.take(1).drop_last() =~= w.take(0));
    }
  }
  assert(n_poll_ends(l2) == if n >= 12 { 2nat } else if n >= 4 { 1 } else { 0 }) by {
    reveal_with_fuel(n_poll_ends, 7);
    let w = whole_2(c);
    assert(w.take(6).drop_last() =~= w.take(5)); assert(w.take(5).drop_last() =~= w.take(4)); assert(w.take(4).drop_last() =~= w.take(3));
    assert(w.take(3).drop_last() =~= w.take(2)); assert(w.take(2).drop_last() =~= w.take(1)); assert(w.take(1).drop_last() =~= w.take(0));
  }
  assert(utilities_inv(l1));
  assert(utilities_inv(l2)) by {
    assert forall |i: int| #[trigger] (wakeup_guarantee().acceptance)(l2, i) implies (wakeup_guarantee().validity)(l2, i) by {
      assert(i == 2);
      begin_at(l2, 0, 2);
      assert(ue::is_pass_waker(l2[1]) && ul::in_current_poll_cycle(l2, 1, 2));
    }
  }
}

proof fn promises_kept(c: UID, input: u64, limits: Limits, n: int)
  requires 0 <= n <= 19, input <= 1000,
  ensures
    keeps_promise(moment(c, input, limits, n).state.tasks[t1()], promise_1(input, c)),
    keeps_promise(moment(c, input, limits, n).state.tasks[t2()], promise_2(c)),
{
  let l = moment(c, input, limits, n).state.tasks[t1()];
  if n >= 9 {
    let w = whole_1(c, input);
    assert(l =~= w);
    let f = |e: UtilityEvent| is_entry(e);
    assert(entries_of(w) =~= seq![w[1], w[2], w[3]]) by {
      reveal(Seq::filter);
      reveal_with_fuel(Seq::filter, 6);
      assert(w.drop_last() =~= w.take(4)); assert(w.take(4).drop_last() =~= w.take(3)); assert(w.take(3).drop_last() =~= w.take(2));
      assert(w.take(2).drop_last() =~= w.take(1)); assert(w.take(1).drop_last() =~= w.take(0));
    }
    let entries = entries_of(l);
    assert(settles(entries[2], c));
    assert(entries[1] == UtilityEvent::NonRuntime(written(Event::Computed { input, answer: (2 * input) as u64 })));
    assert(has_right_answer(entries, input));
  }
}

// === All together ===

proof fn channel_ok(c: UID, input: u64, limits: Limits)
  ensures channel_keeps_its_promises(the_run(c, input, limits), t1(), t2(), c),
{
  hide(written);
  hide(cache::written);
  let run = the_run(c, input, limits);
  assert(sends_settle(run, t1(), c));
  assert(nobody_waits_in_vain(run, t2(), c));
  assert(wakes_have_a_cause(run, t2(), c));
  assert(sends_wake(run, t1(), t2(), c)) by {
    assert forall |i: int, k: int, end: int| 0 <= i < run.len() && 0 <= k < end < run[i].state.tasks[t1()].len()
      && settles(#[trigger] run[i].state.tasks[t1()][k], c) && ue::is_poll_end(#[trigger] run[i].state.tasks[t1()][end])
      implies !waits_now_for(run[i].state, t2(), c) by { where_they_are(c, input, limits, i); }
  }
}

proof fn it_asks_in_the_first_tick(c: UID, input: u64, limits: Limits)
  ensures asked_the_system(the_run(c, input, limits), 0, 0, 15),
{
  let run = the_run(c, input, limits);
  let (r0, r) = (run[0].state.workers[0].reactor, run[15].state.workers[0].reactor);
  reactor_log_rules(1);
  reveal_with_fuel(reactor_after, 2);
  assert(n_logged(0) == 0 && n_logged(15) == 10);
  assert(r0 == reactor_after(0) && r == reactor_after(1) && r0.len() == 0 && r.len() == 5);
  assert(r[2] == clock_shows(1) && r[3] == no_events());
  assert(rl::is_get_current_time_at(r, 2) && rl::is_poll_events_at(r, 3));
}

/// Of the run from moment s on.
proof fn code_ok(c: UID, input: u64, limits: Limits, tid: TaskId, s: int)
  requires limits.per_tick >= 1, tid == t1() && s == 5 || tid == t2() && s == 0,
  ensures code_is_right(later(the_run(c, input, limits), s), tid),
{
  hide(written);
  hide(cache::written);
  hide(is_idle);
  hide(owns);
  hide(keeps_the_rules);
  let whole = the_run(c, input, limits);
  let run = later(whole, s);
  rules_hold(c, input, limits, s);
  assert forall |i: int| 0 <= i < run.len() implies run[i] == whole[i + s] && (#[trigger] is_idle(run[i].state, tid) ==> tid == t2() && 4 <= i <= 7) by {
    where_they_are(c, input, limits, i + s);
  }
  assert(each_tick_asks_the_system(run)) by {
    assert forall |w: WorkerId, i: int, j: int| 0 < i < j < run.len() && run[0].state.has_worker(w)
      && #[trigger] begins_at(states(run), w, i) && #[trigger] begins_at(states(run), w, j)
      implies asked_the_system(run, w, i - 1, j - 1) by {
      let (l, l2) = (states(run)[i].workers[w].log, states(run)[j].workers[w].log);
      assert(l.last() == event(n_logged(i + s) - 1) && l2.last() == event(n_logged(j + s) - 1));
      assert(i + s == 1 && j + s == 16);
      it_asks_in_the_first_tick(c, input, limits);
    }
  }
  assert forall |i: int| 0 <= i < run.len() implies logs_fit(#[trigger] run[i], tid) by {
    logs_of_tasks(c, input, limits, i + s);
  }
  assert(sources_wake(run, tid)) by {
    assert forall |i: int, t: int| #[trigger] is_idle_from(states(run), tid, i, i + 1) && #[trigger] source_came(run[i], tid, t)
      implies !begins_at(states(run), watcher(run[i], tid, t), i + 1) by { assert(is_idle(states(run)[i], tid)); }
  }
  assert(sleeps_are_limited(run)) by {
    assert forall |i: int, w: WorkerId, k: int| 0 <= i < run.len() && #[trigger] run[i].state.has_worker(w) && 0 <= k < run[i].state.workers[w].reactor.len()
      implies (#[trigger] run[i].state.workers[w].reactor[k] matches re::ReactorEvent::Outbound(re::OutboundCall::PollEvents { timeout, .. })
        ==> (timeout matches Some(d) && d <= longest_sleep())) by { reveal_with_fuel(reactor_after, 3); }
  }
  // The waker of task 2 is called once, in the step to moment 8 of the whole run. Task 2 is in the queue right after.
  assert(calls_wake(run, tid)) by {
    assert forall |i: int| 0 <= i < run.len() - 1 implies ({
      ||| (#[trigger] run[i + 1]).calls == run[i].calls
      ||| {
        &&& run[i + 1].calls.len() == run[i].calls.len() + 1 && run[i + 1].calls.drop_last() == run[i].calls
        &&& run[i + 1].calls.last() == tid ==> !is_idle(run[i + 1].state, tid)
      }
    }) by {
      if i + s == 7 { assert(run[i + 1].calls.drop_last() =~= run[i].calls); }
    }
    assert forall |i: int, j: int, m: int| #[trigger] is_idle_from(states(run), tid, i, j) && was_called_in_last_poll(run, tid, i) && i < m <= j
      implies !#[trigger] owner_begins(states(run), tid, m) by { assert(is_idle(states(run)[i], tid)); }
  }
  assert(yields_wake(run, tid)) by {
    assert forall |i: int, j: int, m: int| #[trigger] is_idle_from(states(run), tid, i, j) && yielded(run[i], tid) && i < m <= j
      implies !#[trigger] owner_begins(states(run), tid, m) by { assert(is_idle(states(run)[i], tid)); }
  }
  assert(idle_tasks_do_nothing(states(run), tid)) by {
    assert forall |i: int, j: int| #[trigger] is_idle_from(states(run), tid, i, j) implies states(run)[j].tasks[tid] == states(run)[i].tasks[tid] by {
      assert(is_idle(states(run)[i], tid) && is_idle(states(run)[j], tid));
    }
  }
}

pub proof fn all_conditions_can_hold(c: UID, input: u64, limits: Limits, times: TimeLimits)
  requires
    enough(limits, times),
    input <= 1000,
  ensures
    is_run_of_the_program(the_run(c, input, limits), t1(), t2(), 5, c, input, times, 5),
    // Task 2 waits already when task 1 is spawned, and then it is finished.
    is_idle(the_run(c, input, limits)[5].state, t2()),
    is_finished(the_run(c, input, limits)[19].state, t2()),
{
  hide(keeps_the_rules);
  hide(polls_fit);
  hide(keeps_promise);
  hide(code_is_right);
  hide(is_idle);
  hide(channel_keeps_its_promises);
  let run = the_run(c, input, limits);
  let of_1 = later(run, 5);
  code_ok(c, input, limits, t1(), 5);
  code_ok(c, input, limits, t2(), 0);
  assert(later(run, 0) =~= run);
  channel_ok(c, input, limits);
  assert forall |i: int| 0 <= i < run.len() implies ({
    &&& queues_are_limited(#[trigger] states(run)[i], t2()) && polls_fit(states(run)[i], t2())
    &&& keeps_promise(states(run)[i].tasks[t2()], promise_2(c))
  }) by {
    worker_facts(i, 1);
    logs_of_tasks(c, input, limits, i);
    promises_kept(c, input, limits, i);
  }
  assert forall |i: int| 0 <= i < of_1.len() implies ({
    &&& queues_are_limited(#[trigger] states(of_1)[i], t1()) && polls_fit(states(of_1)[i], t1())
    &&& keeps_promise(states(of_1)[i].tasks[t1()], promise_1(input, c))
  }) by {
    worker_facts(i + 5, 1);
    logs_of_tasks(c, input, limits, i + 5);
    promises_kept(c, input, limits, i + 5);
  }
  where_they_are(c, input, limits, 0);
  where_they_are(c, input, limits, 5);
  where_they_are(c, input, limits, 19);
}

/// So the conditions of the theorem in time can hold together, too: here for task 2.
pub proof fn the_theorem_applies(c: UID, input: u64, limits: Limits, times: TimeLimits)
  requires
    enough(limits, times),
    input <= 1000,
  ensures
    theorem_applies(the_run(c, input, limits), t2(), limits_2(the_run(c, input, limits), times, 5)),
{
  hide(runs_from_the_start);
  hide(channel_keeps_its_promises);
  hide(theorem_applies);
  let run = the_run(c, input, limits);
  all_conditions_can_hold(c, input, limits, times);
  // The run ends before the time at which task 1 must have sent.
  sum_of_times(run, times, 5);
  theorem_applies_to_a_receiver(run, t1(), t2(), limits_2(run, times, 5), promise_2(c), c);
}

}
