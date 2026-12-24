use vstd::prelude::*;
use crate::composed::spec::state::*;
use crate::composed::spec::types::*;
#[cfg(verus_keep_ghost)]
use crate::composed::spec::assumptions::*;
#[cfg(verus_keep_ghost)]
use crate::composed::spec::progress::{
  composed_module_spec, composed_progress, composed_well_formed, queue_logs_agree};
#[cfg(verus_keep_ghost)]
use crate::composed::proof::assumption_satisfiable::{env_N, ete_reachable_N};
#[cfg(verus_keep_ghost)]
use crate::framework::module_spec::{env_progress_n_step, env_progress_n_zero};
#[cfg(verus_keep_ghost)]
use crate::executor::invariants::*;
#[allow(unused_imports)]
use crate::executor::invariants::Numbers;
#[cfg(verus_keep_ghost)]
use crate::executor::invariants::fifo_task_selection::*;
#[cfg(verus_keep_ghost)]
use crate::executor::invariants::looks_at_global_queue::*;
#[cfg(verus_keep_ghost)]
use crate::executor::invariants::valid_task_polling::*;
#[cfg(verus_keep_ghost)]
use crate::executor::proof::local_wait::*;
#[cfg(verus_keep_ghost)]
use crate::executor::proof::progress::*;
use crate::executor::spec::events::*;
#[allow(unused_imports)]
use crate::executor::spec::global_log::*;
use crate::executor::spec::log as el;
#[allow(unused_imports)]
use crate::executor::spec::log::*;
use crate::executor::spec::types::*;
#[cfg(verus_keep_ghost)]
use crate::framework::action_safety::action_safety_satisfied;
#[cfg(verus_keep_ghost)]
use crate::framework::local_liveness::local_liveness_satisfied;

// The executor's half of the example runs, shared by all of them. Each tick is logged as the
// real one does: it polls until it finds nothing to run, parks, and does so again.
//
//   tick 1: finds the new task tid in the global queue and polls it: Pending.
//   tick 2: finds nothing. During the park tid is woken; it is polled: Ready.
//   each later tick: finds nothing.
//
// All of it holds for any `fair` numbers of the runtime and any bounds of the queues, as long as
// one task fits into the local queue.

verus! {

/// What stays the same along a run.
pub ghost struct Setting {
  pub numbers: Numbers,
  pub max_local_q: nat,
  pub max_global_q: nat,
}

impl Setting {
  pub open spec fn ok(self) -> bool {
    self.numbers.fair() && self.max_local_q >= 1
  }
}

/// A look at the global queue that found `entry`; the local queue is empty then.
pub open spec fn look(entry: Option<Joined>) -> ExecutorEvent {
  ExecutorEvent::Outbound(OutboundCall::TakeGlobal { entry, first: false })
}

pub open spec fn poll(tid: TID, result: PollResult<()>) -> ExecutorEvent {
  ExecutorEvent::Outbound(OutboundCall::PollTask {
    task_id: tid, task: None, result, consumed: 1, joined: Seq::empty(), yielded: false,
  })
}

pub open spec fn park(joined: Seq<Joined>) -> ExecutorEvent {
  ExecutorEvent::Outbound(OutboundCall::Park { joined })
}

pub open spec fn tick_begin() -> ExecutorEvent {
  ExecutorEvent::Inbound(InboundCall::Tick { result: None })
}

pub open spec fn tick_end() -> ExecutorEvent {
  ExecutorEvent::Inbound(InboundCall::Tick { result: Some(()) })
}

pub open spec fn new_task(tid: TID) -> Joined {
  Joined { id: tid, how: How::Spawned }
}

pub open spec fn woken(tid: TID) -> Joined {
  Joined { id: tid, how: How::Woken }
}

pub open spec fn first_tick(tid: TID) -> Log {
  seq![
    tick_begin(), look(Some(new_task(tid))), poll(tid, PollResult::Pending), look(None),
    park(Seq::empty()), look(None), tick_end(),
  ]
}

pub open spec fn second_tick(tid: TID) -> Log {
  seq![
    tick_begin(), look(None), park(seq![woken(tid)]), poll(tid, PollResult::Ready(())), look(None),
    tick_end(),
  ]
}

pub open spec fn idle_tick() -> Log {
  seq![tick_begin(), look(None), park(Seq::empty()), look(None), tick_end()]
}

/// The executor's log after the first tick, and after the second.
pub open spec fn bexec1(tid: TID) -> Log { first_tick(tid) }
pub open spec fn bexec2(tid: TID) -> Log { bexec1(tid) + second_tick(tid) }

/// The global queue's log before the first tick, after it, and after the second.
pub open spec fn bglob0(tid: TID) -> GlobalLog { seq![GlobalEvent::Joined(new_task(tid))] }
pub open spec fn bglob1(tid: TID) -> GlobalLog {
  bglob0(tid) + seq![GlobalEvent::Taken(new_task(tid)), GlobalEvent::FoundEmpty, GlobalEvent::FoundEmpty]
}
pub open spec fn two_empty() -> GlobalLog { seq![GlobalEvent::FoundEmpty, GlobalEvent::FoundEmpty] }
pub open spec fn bglob2(tid: TID) -> GlobalLog { bglob1(tid) + two_empty() }

pub open spec fn example_state(
  x: Setting, executor_log: Log, global_log: GlobalLog,
  reactor_log: crate::reactor::spec::log::Log, task_logs: Map<TaskId, crate::utilities::spec::log::Log>,
) -> ComposedState {
  ComposedState {
    executor_log, global_log, reactor_log, task_logs,
    numbers: x.numbers, max_local_q: x.max_local_q, max_global_q: x.max_global_q,
  }
}

/// Before the first tick; another thread has spawned tid.
pub open spec fn bs0(x: Setting, tid: TID) -> ComposedState {
  crate::composed::proof::assumption_satisfiable::arrival_witness(
    tid, x.numbers, x.max_local_q, x.max_global_q)
}

// === What a tick that polls at most once needs ===

/// So the log keeps to the executor's rules: `p` is where the tick polls, or no index in it. The
/// queue facts are left to the caller.
pub open spec fn quiet_events(l: Log) -> bool {
  forall |i: int| 0 <= i < l.len() ==> {
    let e = #[trigger] l[i];
    &&& !is_look_first(e)
    &&& is_poll_task(e) ==> !get_poll_yielded(e) && get_poll_result(e) != PollResult::<()>::Invalid
    &&& is_take_global(e) && get_global_entry(e) is Some ==>
      get_global_entry(e)->0.how is Spawned
  }
}

pub proof fn quiet_no_yields(l: Log, tid: TID)
  requires
    quiet_events(l),
  ensures
    yields_waiting(l, tid) == 0,
  decreases l.len(),
{
  if l.len() > 0 {
    assert forall |i: int| 0 <= i < l.drop_last().len() implies #[trigger] l.drop_last()[i] == l[i] by { }
    assert(l.last() == l[l.len() - 1]);
    assert(quiet_events(l.drop_last())) by {
      assert forall |i: int| 0 <= i < l.len() - 1 implies ({
        let e = #[trigger] l.drop_last()[i];
        &&& !is_look_first(e)
        &&& is_poll_task(e) ==> !get_poll_yielded(e) && get_poll_result(e) != PollResult::<()>::Invalid
        &&& is_take_global(e) && get_global_entry(e) is Some ==>
          get_global_entry(e)->0.how is Spawned
      }) by { assert(l.drop_last()[i] == l[i]); }
    }
    quiet_no_yields(l.drop_last(), tid);
  }
}

/// With at most two polls and no look first, the rules on the looks first hold for every `fair`
/// number.
pub proof fn quiet_looks_first(l: Log, c: Numbers)
  requires
    quiet_events(l),
    c.fair(),
    count_poll_tasks_in_range(l, 0, l.len() as int) <= 2,
  ensures
    action_safety_satisfied(looks_first_often(c.every), l),
    action_safety_satisfied(looks_first_rarely(c.every), l),
    action_safety_satisfied(takes_only_waiting_yields(), l),
{
  let often = looks_first_often(c.every);
  assert forall |i: int| #[trigger] (often.acceptance)(l, i) implies (often.validity)(l, i) by {
    assert forall |start: int| 0 <= start <= i && !looks_first_between(l, start, i)
      implies #[trigger] count_poll_tasks_in_range(l, start, i) < c.every by {
      polls_split(l, 0, start, l.len() as int);
      polls_split(l, start, i, l.len() as int);
      polls_include(l, i, l.len() as int, i);
    }
  }
  let rarely = looks_first_rarely(c.every);
  assert forall |i: int| #[trigger] (rarely.acceptance)(l, i) implies (rarely.validity)(l, i) by {
    assert(!is_look_first(l[i]));
  }
  let drops = takes_only_waiting_yields();
  assert forall |i: int| #[trigger] (drops.acceptance)(l, i) implies (drops.validity)(l, i) by {
  }
}

// === One more event ===

pub proof fn looks_step(l: Log, n: int)
  requires
    0 <= n < l.len(),
  ensures
    looks_in_log(l.take(n + 1)) == if is_take_global(l[n]) {
      looks_in_log(l.take(n)).push(get_global_entry(l[n]))
    } else {
      looks_in_log(l.take(n))
    },
{
  assert(l.take(n + 1).drop_last() =~= l.take(n));
}

pub proof fn global_looks_step(g: GlobalLog, n: int)
  requires
    0 <= n < g.len(),
  ensures
    looks_in_global_log(g.take(n + 1)) == match g[n] {
      GlobalEvent::Waking(_) | GlobalEvent::Joined(_) => looks_in_global_log(g.take(n)),
      GlobalEvent::Taken(entry) => looks_in_global_log(g.take(n)).push(Some(entry)),
      GlobalEvent::FoundEmpty => looks_in_global_log(g.take(n)).push(None),
    },
{
  assert(g.take(n + 1).drop_last() =~= g.take(n));
}

// === The two ticks ===

pub proof fn bexec2_idx(tid: TID)
  ensures
    bexec1(tid).len() == 7,
    bexec2(tid).len() == 13,
    bexec1(tid) =~= bexec2(tid).subrange(0, 7),
    bexec1(tid) =~= bexec2(tid).take(7),
    forall |j: int| 0 <= j < 7 ==> bexec2(tid)[j] == bexec1(tid)[j],
    bexec2(tid)[0] == tick_begin(),
    bexec2(tid)[1] == look(Some(new_task(tid))),
    bexec2(tid)[2] == poll(tid, PollResult::Pending),
    bexec2(tid)[3] == look(None),
    bexec2(tid)[4] == park(Seq::empty()),
    bexec2(tid)[5] == look(None),
    bexec2(tid)[6] == tick_end(),
    bexec2(tid)[7] == tick_begin(),
    bexec2(tid)[8] == look(None),
    bexec2(tid)[9] == park(seq![woken(tid)]),
    bexec2(tid)[10] == poll(tid, PollResult::Ready(())),
    bexec2(tid)[11] == look(None),
    bexec2(tid)[12] == tick_end(),
{
}

/// Which event is what: the rest is nothing of the kind.
pub proof fn bexec2_flags(tid: TID, k: int)
  ensures
    is_tick_begin_at(bexec2(tid), k) <==> k == 0 || k == 7,
    is_tick_end_at(bexec2(tid), k) <==> k == 6 || k == 12,
    is_park_at(bexec2(tid), k) <==> k == 4 || k == 9,
    is_poll_task_at(bexec2(tid), k) <==> k == 2 || k == 10,
    is_take_global_at(bexec2(tid), k) <==> k == 1 || k == 3 || k == 5 || k == 8 || k == 11,
{
  bexec2_idx(tid);
}

pub proof fn bexec1_flags(tid: TID, k: int)
  ensures
    is_tick_begin_at(bexec1(tid), k) <==> k == 0,
    is_tick_end_at(bexec1(tid), k) <==> k == 6,
    is_park_at(bexec1(tid), k) <==> k == 4,
    is_poll_task_at(bexec1(tid), k) <==> k == 2,
    is_take_global_at(bexec1(tid), k) <==> k == 1 || k == 3 || k == 5,
{
}

pub proof fn bexec1_idx(tid: TID)
  ensures
    bexec1(tid).len() == 7,
    bexec1(tid)[2] == poll(tid, PollResult::Pending),
{
}

pub proof fn bexec2_queue(tid: TID)
  ensures
    forall |i: int| 0 <= i <= 13 ==> #[trigger] fifo_queue_at(bexec2(tid), i)
      =~= if i == 2 || i == 10 { seq![tid] } else { Seq::empty() },
{
  let l = bexec2(tid);
  bexec2_idx(tid);
  let none = Seq::<TID>::empty();
  assert(ids(seq![new_task(tid)]) =~= seq![tid]);
  assert(ids(seq![woken(tid)]) =~= seq![tid]);
  assert(ids(Seq::empty()) =~= none);
  assert(fifo_queue_at(l, 0) =~= none);
  assert(fifo_queue_at(l, 1) =~= none);
  assert(fifo_queue_at(l, 2) =~= seq![tid]);
  assert(fifo_queue_at(l, 3) =~= none);
  assert(fifo_queue_at(l, 4) =~= none);
  assert(fifo_queue_at(l, 5) =~= none);
  assert(fifo_queue_at(l, 6) =~= none);
  assert(fifo_queue_at(l, 7) =~= none);
  assert(fifo_queue_at(l, 8) =~= none);
  assert(fifo_queue_at(l, 9) =~= none);
  assert(fifo_queue_at(l, 10) =~= seq![tid]);
  assert(fifo_queue_at(l, 11) =~= none);
  assert(fifo_queue_at(l, 12) =~= none);
  assert(fifo_queue_at(l, 13) =~= none);
}

pub proof fn bexec1_queue(tid: TID)
  ensures
    forall |i: int| 0 <= i <= 7 ==> #[trigger] fifo_queue_at(bexec1(tid), i)
      =~= if i == 2 { seq![tid] } else { Seq::empty() },
{
  bexec2_idx(tid);
  bexec2_queue(tid);
  assert forall |i: int| 0 <= i <= 7 implies #[trigger] fifo_queue_at(bexec1(tid), i)
    =~= if i == 2 { seq![tid] } else { Seq::empty() } by {
    fifo_queue_prefix_preserved(bexec1(tid), bexec2(tid), i);
  }
}

/// The executor's rules hold after the second tick, and so after the first.
#[verifier::rlimit(40)]
pub proof fn bexec2_exec_inv(tid: TID, c: Numbers)
  requires
    c.fair(),
  ensures
    executor_inv(bexec2(tid), c),
{
  let l = bexec2(tid);
  bexec2_idx(tid);
  bexec2_queue(tid);
  let fifo = fifo_task_selection();
  assert forall |i: int| #[trigger] (fifo.acceptance)(l, i) implies (fifo.validity)(l, i) by {
    bexec2_flags(tid, i);
    assert(fifo_queue_at(l, i)[0] == tid);
  }
  let valid = valid_task_polling();
  assert forall |i: int| #[trigger] (valid.acceptance)(l, i) implies (valid.validity)(l, i) by {
    bexec2_flags(tid, i);
    assert(get_joined(l[1])[0] == new_task(tid));
    assert(spawns(l[1], tid));
    assert forall |j: int| 0 <= j < i implies !(is_poll_task_at(l, j)
      && get_poll_result(#[trigger] l[j]) == PollResult::<()>::Ready(())) by { bexec2_flags(tid, j); }
  }
  let parks = tick_has_park::tick_has_park();
  assert forall |i: int| #[trigger] (parks.acceptance)(l, i) implies (parks.validity)(l, i) by {
    bexec2_flags(tid, i);
    let p = if i == 6 { 4int } else { 9 };
    assert(is_park_at(l, p));
    assert forall |k: int| p < k <= i implies !is_tick_begin_at(l, k) by { bexec2_flags(tid, k); }
  }
  let looks = tick_looks_at_global(c.per_tick);
  assert forall |i: int| #[trigger] (looks.acceptance)(l, i) implies (looks.validity)(l, i) by {
    bexec2_flags(tid, i);
    let p = i - 1;
    assert(is_take_global_at(l, p));
    assert(fifo_queue_at(l, p + 1).len() == 0);
    reveal_with_fuel(find_last_tick_begin, 9);
    assert(find_last_tick_begin(l, i) <= p);
  }
  assert(count_poll_tasks_in_range(l, 0, 13) == 2) by {
    reveal_with_fuel(count_poll_tasks_in_range, 14);
  }
  assert(quiet_events(l));
  quiet_looks_first(l, c);
  let runs = tick_polls_if_runnable::tick_polls_if_runnable();
  assert forall |i: int| #[trigger] (runs.acceptance)(l, i) implies
    exists |j: int| #![trigger (runs.fulfillment)(l, i, j)]
      j > i && (runs.fulfillment)(l, i, j) && (runs.timely)(l, i, j) by {
    bexec2_flags(tid, i);
    assert(fifo_queue_at(l, i).len() == 0);
  }
}

#[verifier::rlimit(40)]
pub proof fn bexec1_exec_inv(tid: TID, c: Numbers)
  requires
    c.fair(),
  ensures
    executor_inv(bexec1(tid), c),
{
  let l = bexec1(tid);
  bexec1_queue(tid);
  let fifo = fifo_task_selection();
  assert forall |i: int| #[trigger] (fifo.acceptance)(l, i) implies (fifo.validity)(l, i) by {
    assert(fifo_queue_at(l, i)[0] == tid);
  }
  let valid = valid_task_polling();
  assert forall |i: int| #[trigger] (valid.acceptance)(l, i) implies (valid.validity)(l, i) by {
    assert(get_joined(l[1])[0] == new_task(tid));
    assert(spawns(l[1], tid));
  }
  let parks = tick_has_park::tick_has_park();
  assert forall |i: int| #[trigger] (parks.acceptance)(l, i) implies (parks.validity)(l, i) by {
    assert(is_park_at(l, 4));
  }
  let looks = tick_looks_at_global(c.per_tick);
  assert forall |i: int| #[trigger] (looks.acceptance)(l, i) implies (looks.validity)(l, i) by {
    assert(is_take_global_at(l, 5));
    assert(fifo_queue_at(l, 6).len() == 0);
    reveal_with_fuel(find_last_tick_begin, 9);
  }
  assert(count_poll_tasks_in_range(l, 0, 7) == 1) by {
    reveal_with_fuel(count_poll_tasks_in_range, 9);
  }
  assert(quiet_events(l));
  quiet_looks_first(l, c);
  let runs = tick_polls_if_runnable::tick_polls_if_runnable();
  assert forall |i: int| #[trigger] (runs.acceptance)(l, i) implies
    exists |j: int| #![trigger (runs.fulfillment)(l, i, j)]
      j > i && (runs.fulfillment)(l, i, j) && (runs.timely)(l, i, j) by {
    assert(fifo_queue_at(l, i).len() == 0);
  }
}

pub proof fn bexec1_exec_progress(tid: TID, c: Numbers)
  requires
    c.fair(),
  ensures
    crate::executor::executor_progress(Seq::<ExecutorEvent>::empty(), bexec1(tid), c),
{
  let l = bexec1(tid);
  bexec1_exec_inv(tid, c);
  assert(Seq::<ExecutorEvent>::empty() =~= l.subrange(0, 0));
}

pub proof fn bexec2_exec_progress(tid: TID, c: Numbers)
  requires
    c.fair(),
  ensures
    crate::executor::executor_progress(bexec1(tid), bexec2(tid), c),
{
  let l = bexec2(tid);
  bexec2_idx(tid);
  bexec2_exec_inv(tid, c);
  assert(crate::executor::is_complete_tick_cycle(l, 7, 13)) by {
    assert forall |k: int| 7 < k < 12 implies
      !#[trigger] is_tick_begin_at(l, k) && !is_tick_end_at(l, k) by { bexec2_flags(tid, k); }
  }
}

// === The global queue ===

pub proof fn bglob_queue(tid: TID)
  ensures
    first_in_first_out(bglob1(tid)),
    first_in_first_out(bglob2(tid)),
    global_queue(bglob1(tid)) =~= Seq::empty(),
    global_queue(bglob2(tid)) =~= Seq::empty(),
    bglob0(tid).is_prefix_of(bglob1(tid)),
    bglob1(tid).is_prefix_of(bglob2(tid)),
{
  let g = bglob2(tid);
  let none = Seq::<Joined>::empty();
  assert(global_queue_at(g, 0) =~= none);
  assert(global_queue_at(g, 1) =~= seq![new_task(tid)]);
  assert(global_queue_at(g, 2) =~= none);
  assert(global_queue_at(g, 3) =~= none);
  assert(global_queue_at(g, 4) =~= none);
  assert(global_queue_at(g, 5) =~= none);
  assert(global_queue_at(g, 6) =~= none);
  let g1 = bglob1(tid);
  assert(global_queue_at(g1, 0) =~= none);
  assert(global_queue_at(g1, 1) =~= seq![new_task(tid)]);
  assert(global_queue_at(g1, 2) =~= none);
  assert(global_queue_at(g1, 3) =~= none);
  assert(global_queue_at(g1, 4) =~= none);
}

#[verifier::rlimit(40)]
pub proof fn blogs_agree(tid: TID)
  ensures
    logs_agree(bexec1(tid), bglob1(tid)),
    logs_agree(bexec2(tid), bglob2(tid)),
{
  let (l, g) = (bexec2(tid), bglob2(tid));
  bexec2_idx(tid);
  looks_step(l, 0); looks_step(l, 1); looks_step(l, 2); looks_step(l, 3); looks_step(l, 4);
  looks_step(l, 5); looks_step(l, 6); looks_step(l, 7); looks_step(l, 8); looks_step(l, 9);
  looks_step(l, 10); looks_step(l, 11); looks_step(l, 12);
  global_looks_step(g, 0); global_looks_step(g, 1); global_looks_step(g, 2);
  global_looks_step(g, 3); global_looks_step(g, 4); global_looks_step(g, 5);
  assert(l.take(0) =~= Seq::empty());
  assert(g.take(0) =~= Seq::empty());
  assert(l.take(13) =~= l);
  assert(g.take(6) =~= g);
  assert(g.take(4) =~= bglob1(tid));
}

/// All that `composed_progress` asks of the two logs of the queues.
pub proof fn queue_logs_agree_quiet(s: ComposedState)
  requires
    logs_agree(s.executor_log, s.global_log),
    first_in_first_out(s.global_log),
    quiet_events(s.executor_log),
  ensures
    queue_logs_agree(s),
{
  assert forall |t: TID| #[trigger] yields_waiting(s.executor_log, t)
    <= global_queue(s.global_log).to_multiset().count(Joined { id: t, how: How::Yielded }) by {
    quiet_no_yields(s.executor_log, t);
  }
}

proof fn bexec_quiet(tid: TID)
  ensures
    quiet_events(bexec1(tid)),
    quiet_events(bexec2(tid)),
{
  bexec2_idx(tid);
}

pub proof fn bqueue_logs_agree(s: ComposedState, tid: TID)
  requires
    s.executor_log == bexec1(tid) && s.global_log == bglob1(tid)
      || s.executor_log == bexec2(tid) && s.global_log == bglob2(tid),
  ensures
    queue_logs_agree(s),
{
  hide(quiet_events);
  hide(queue_logs_agree);
  hide(logs_agree);
  hide(first_in_first_out);
  bexec_quiet(tid);
  bglob_queue(tid);
  blogs_agree(tid);
  queue_logs_agree_quiet(s);
}

// === The env's clauses on the queues ===

pub proof fn bexec_env(s: ComposedState, tid: TID)
  requires
    s.executor_log == bexec1(tid) && s.global_log == bglob1(tid)
      || s.executor_log == bexec2(tid) && s.global_log == bglob2(tid),
    s.max_local_q >= 1,
  ensures
    tid_unique(s.executor_log, tid),
    queue_length_bounded(s),
    global_queue_bounded(s, tid),
{
  bexec1_queue(tid);
  bexec2_queue(tid);
  bexec2_idx(tid);
  assert(global_queue(s.global_log) =~= Seq::empty()) by { bglob_queue(tid); }
  bspawned_once(tid);
}

proof fn bspawned_once(tid: TID)
  ensures
    tid_unique(bexec1(tid), tid),
    tid_unique(bexec2(tid), tid),
{
  let l = bexec2(tid);
  bexec2_idx(tid);
  assert forall |i: int| 0 <= i < l.len() && spawns(#[trigger] l[i], tid) implies i == 1 by {
    if i == 9 { assert(get_joined(l[9]) == seq![woken(tid)]); }
  }
  assert forall |i: int| 0 <= i < 7 && spawns(#[trigger] bexec1(tid)[i], tid) implies i == 1 by {
    assert(bexec1(tid)[i] == l[i]);
  }
}

pub proof fn bpoll_count_bexec1(tid: TID)
  ensures
    count_polls_for_tid(bexec1(tid), tid) == 1,
{
  let l = bexec1(tid);
  polls_one_more(l, tid, 0); polls_one_more(l, tid, 1); polls_one_more(l, tid, 2);
  polls_one_more(l, tid, 3); polls_one_more(l, tid, 4); polls_one_more(l, tid, 5);
  polls_one_more(l, tid, 6);
  assert(l.take(0) =~= Seq::empty());
  assert(l.take(7) =~= l);
}

pub proof fn polls_one_more(l: Log, tid: TID, n: int)
  requires
    0 <= n < l.len(),
  ensures
    count_polls_for_tid(l.take(n + 1), tid)
      == count_polls_for_tid(l.take(n), tid) + if is_poll_task_for_id_at(l, n, tid) { 1nat } else { 0 },
{
  assert(l.take(n + 1).subrange(0, n) =~= l.take(n));
}

/// tid's last poll is the one in the last tick.
pub proof fn blast_poll(tid: TID)
  ensures
    last_poll_is_pending(bexec1(tid), tid),
    last_poll_idx_for_id(bexec1(tid), tid) == 2,
    !last_poll_is_pending(bexec2(tid), tid),
    last_poll_idx_for_id(bexec2(tid), tid) == 10,
    is_poll_ready_for_id_at(bexec2(tid), 10, tid),
    task_polled_to_ready(bexec2(tid), tid),
{
  let (l1, l2) = (bexec1(tid), bexec2(tid));
  bexec2_idx(tid);
  assert(is_poll_task_for_id_at(l1, 2, tid) && is_poll_task_for_id_at(l2, 10, tid));
  last_poll_idx_properties(l1, tid);
  last_poll_idx_properties(l2, tid);
  bexec1_flags(tid, last_poll_idx_for_id(l1, tid));
  bexec2_flags(tid, last_poll_idx_for_id(l2, tid));
  assert(l2[10] == poll(tid, PollResult::Ready(())));
}


// === The composed layer ===

/// Every poll in the log is one of tid.
pub open spec fn polls_only(l: Log, tid: TID) -> bool {
  forall |i: int| #[trigger] is_poll_task_at(l, i) ==> get_poll_task_id(l[i]) == tid
}

/// The executor's view of the only task agrees with its log. Either tid was polled in the step
/// and its log grew, or nothing happened to it.
pub proof fn observation_holds(s: ComposedState, s2: ComposedState, tid: TID)
  requires
    is_prefix_of(s.executor_log, s2.executor_log),
    polls_only(s2.executor_log, tid),
    s2.task_logs.contains_key(tid),
    forall |t: TaskId| #[trigger] s.task_logs.contains_key(t) ==> t == tid,
    ({
      ||| has_poll_task_for_id_after(s2.executor_log, tid, s.executor_log.len() as int)
        && (s.task_logs.contains_key(tid) ==> s.task_logs[tid].len() < s2.task_logs[tid].len())
      ||| s2.task_logs == s.task_logs
        && !has_poll_task_for_id_after(s2.executor_log, tid, s.executor_log.len() as int)
    }),
    last_poll_is_pending(s2.executor_log, tid) ==>
      crate::composed::spec::alignment::task_log_ends_with_pending(s2.task_logs[tid]),
    forall |t: TaskId| #[trigger] s2.task_logs.contains_key(t) ==> t == tid,
  ensures
    crate::composed::spec::alignment::observation_consistency_state(s2),
    crate::composed::spec::alignment::observation_consistency_step(s, s2),
{
  use crate::composed::spec::alignment::*;
  let l = s2.executor_log;
  let start = s.executor_log.len() as int;
  assert forall |t: TaskId| has_poll_for_id(l, t) implies s2.task_logs.contains_key(t) by {
    let i = choose |i: int| #![trigger l[i]] 0 <= i < l.len() && is_poll_task_for_id_at(l, i, t);
    assert(is_poll_task_at(l, i));
  }
  assert(pending_poll_inv(s2)) by {
    assert forall |t: TaskId| #![trigger s2.task_logs[t]]
      s2.task_logs.contains_key(t) && last_poll_is_pending(l, t)
      implies task_log_ends_with_pending(s2.task_logs[t]) by { assert(t == tid); }
  }
  assert(poll_alignment(s, s2)) by {
    assert forall |t: TaskId| #![trigger s2.task_logs[t]]
      s.task_logs.contains_key(t) && s2.task_logs.contains_key(t)
        && s.task_logs[t].len() < s2.task_logs[t].len()
      implies task_polled_during_progress(l, t, start) by { assert(t == tid); }
  }
  assert forall |t: TaskId, i: int| #![trigger l[i], s2.task_logs[t]]
    start <= i < l.len() && is_poll_task_for_id_at(l, i, t)
    implies t == tid && has_poll_task_for_id_after(l, tid, start) && has_poll_for_id(l, tid) by {
    assert(is_poll_task_at(l, i));
  }
  assert(pending_poll_alignment(s, s2)) by {
    assert forall |t: TaskId, i: int| #![trigger l[i], s2.task_logs[t]]
      start <= i < l.len() && is_poll_pending_for_id_at(l, i, t)
        && (forall |j: int| i < j < l.len() ==> !is_poll_task_for_id_at(l, j, t))
        && s2.task_logs.contains_key(t)
      implies task_log_ends_with_pending(s2.task_logs[t]) by {
      assert(t == tid && is_poll_task_for_id_at(l, i, t));
      last_poll_idx_properties(l, tid);
      let last = last_poll_idx_for_id(l, tid);
      assert(last == i) by {
        if last < i { assert(!is_poll_task_for_id_at(l, i, tid)); }
      }
    }
  }
}

pub proof fn one_park(l: Log, start: int, end: int, p: int)
  requires
    0 <= start <= end <= l.len(),
    start <= p < end ==> is_park_at(l, p),
    forall |i: int| start <= i < end && i != p ==> !#[trigger] is_park_at(l, i),
  ensures
    crate::composed::spec::alignment::count_park_events_in(l, start, end)
      == if start <= p < end { 1nat } else { 0 },
  decreases end - start,
{
  if start < end {
    one_park(l, start + 1, end, p);
  }
}

pub proof fn bexec_parks(tid: TID)
  ensures
    crate::composed::spec::alignment::count_park_events_in(bexec1(tid), 0, 7) == 1,
    crate::composed::spec::alignment::count_park_events_in(bexec2(tid), 7, 13) == 1,
{
  bexec2_idx(tid);
  assert forall |i: int| 0 <= i < 7 && i != 4 implies !#[trigger] is_park_at(bexec1(tid), i) by { bexec1_flags(tid, i); }
  assert forall |i: int| 7 <= i < 13 && i != 9 implies !#[trigger] is_park_at(bexec2(tid), i) by { bexec2_flags(tid, i); }
  one_park(bexec1(tid), 0, 7, 4);
  one_park(bexec2(tid), 7, 13, 9);
}

/// The step from the state before the first tick.
pub proof fn bobservation1(s: ComposedState, s2: ComposedState, tid: TID)
  requires
    s.executor_log =~= Seq::empty(),
    s.task_logs =~= Map::empty(),
    s2.executor_log == bexec1(tid),
    s2.task_logs.contains_key(tid),
    forall |t: TaskId| #[trigger] s2.task_logs.contains_key(t) ==> t == tid,
    crate::composed::spec::alignment::task_log_ends_with_pending(s2.task_logs[tid]),
  ensures
    crate::composed::spec::alignment::observation_consistency_state(s2),
    crate::composed::spec::alignment::observation_consistency_step(s, s2),
{
  assert forall |i: int| #[trigger] is_poll_task_at(bexec1(tid), i) implies
    get_poll_task_id(bexec1(tid)[i]) == tid by { bexec1_flags(tid, i); }
  assert(is_poll_task_for_id_at(s2.executor_log, 2, tid) && s2.executor_log[2] == s2.executor_log[2]);
  observation_holds(s, s2, tid);
}

/// The second step.
pub proof fn bobservation2(s: ComposedState, s2: ComposedState, tid: TID)
  requires
    s.executor_log == bexec1(tid),
    s2.executor_log == bexec2(tid),
    s2.task_logs.contains_key(tid),
    s.task_logs.contains_key(tid) ==> s.task_logs[tid].len() < s2.task_logs[tid].len(),
    forall |t: TaskId| #[trigger] s.task_logs.contains_key(t) ==> t == tid,
    forall |t: TaskId| #[trigger] s2.task_logs.contains_key(t) ==> t == tid,
  ensures
    crate::composed::spec::alignment::observation_consistency_state(s2),
    crate::composed::spec::alignment::observation_consistency_step(s, s2),
{
  bexec2_idx(tid);
  blast_poll(tid);
  assert forall |i: int| #[trigger] is_poll_task_at(bexec2(tid), i) implies
    get_poll_task_id(bexec2(tid)[i]) == tid by { bexec2_flags(tid, i); }
  assert(is_poll_task_for_id_at(s2.executor_log, 10, tid) && s2.executor_log[10] == s2.executor_log[10]);
  observation_holds(s, s2, tid);
}

/// env_N holds before the first tick.
pub proof fn bs0_env(x: Setting, tid: TID)
  requires
    x.ok(),
  ensures
    env_N(bs0(x, tid), tid, 2),
    composed_well_formed(bs0(x, tid)),
{
  let s = bs0(x, tid);
  crate::composed::proof::assumption_satisfiable::env_precondition_satisfiable(
    tid, x.numbers, x.max_local_q, x.max_global_q);
  assert(count_polls_for_tid(s.executor_log, tid) == 0);
  crate::composed::proof::assumption_satisfiable::task_wake_queued_within_vacuous(s, tid, 3);
}

/// Two steps with env_N all along are a run of the kind that the theorem speaks of.
pub proof fn two_steps_reach(s0: ComposedState, s1: ComposedState, s2: ComposedState, tid: TID)
  requires
    composed_progress(s0, s1),
    composed_progress(s1, s2),
    env_N(s0, tid, 2),
    env_N(s1, tid, 2),
    env_N(s2, tid, 2),
  ensures
    ete_reachable_N(s0, s2, 2, 2, tid),
{
  let progress = composed_module_spec().progress;
  let env = |s: ComposedState, t: TaskId| env_N(s, t, 2);
  env_progress_n_zero(progress, s0, env, tid);
  env_progress_n_step(progress, s0, s0, s1, 0, env, tid);
  env_progress_n_step(progress, s0, s1, s2, 1, env, tid);
}


// === Any number of idle ticks after the second ===

pub open spec fn bextexec(tid: TID, k: nat) -> Log
  decreases k,
{
  if k == 0 { bexec2(tid) } else { bextexec(tid, (k - 1) as nat) + idle_tick() }
}

pub open spec fn bextglob(tid: TID, k: nat) -> GlobalLog
  decreases k,
{
  if k == 0 { bglob2(tid) } else { bextglob(tid, (k - 1) as nat) + two_empty() }
}

pub proof fn bextexec_len(tid: TID, k: nat)
  ensures
    bextexec(tid, k).len() == 13 + 5 * k,
  decreases k,
{
  if k > 0 { bextexec_len(tid, (k - 1) as nat); }
}

/// Which event is what: the first 13 are those of `bexec2`, and after them the same five come
/// again and again.
pub proof fn bextexec_flags(tid: TID, k: nat)
  ensures
    bextexec(tid, k).len() == 13 + 5 * k,
    forall |q: int| 0 <= q < 13 ==> #[trigger] bextexec(tid, k)[q] == bexec2(tid)[q],
    forall |q: int| 13 <= q < 13 + 5 * k ==> #[trigger] bextexec(tid, k)[q] == idle_tick()[(q - 13) % 5],
    forall |p: int| #[trigger] is_poll_task_at(bextexec(tid, k), p) <==> p == 2 || p == 10,
  decreases k,
{
  let l = bextexec(tid, k);
  bextexec_len(tid, k);
  if k > 0 {
    let before = (k - 1) as nat;
    bextexec_flags(tid, before);
    let l1 = bextexec(tid, before);
    let n = l1.len() as int;
    assert forall |q: int| 13 <= q < 13 + 5 * k implies #[trigger] l[q] == idle_tick()[(q - 13) % 5] by {
      if q < n {
        assert(l[q] == l1[q]);
      } else {
        assert(l[q] == idle_tick()[q - n]);
        assert((q - 13) % 5 == q - n) by (nonlinear_arith)
          requires n == 13 + 5 * before, n <= q < n + 5;
      }
    }
    assert forall |q: int| 0 <= q < 13 implies #[trigger] l[q] == bexec2(tid)[q] by {
      assert(l[q] == l1[q]);
    }
  }
  assert forall |p: int| #[trigger] is_poll_task_at(l, p) <==> p == 2 || p == 10 by {
    bexec2_flags(tid, p);
    if 0 <= p < 13 {
      assert(l[p] == bexec2(tid)[p]);
    } else if 13 <= p < l.len() {
      assert(l[p] == idle_tick()[(p - 13) % 5]);
    }
  }
}

pub proof fn bextexec_queue(tid: TID, k: nat, i: int)
  requires
    0 <= i <= bextexec(tid, k).len(),
  ensures
    fifo_queue_at(bextexec(tid, k), i) =~= if i == 2 || i == 10 { seq![tid] } else { Seq::empty() },
  decreases i,
{
  let l = bextexec(tid, k);
  bextexec_flags(tid, k);
  if i <= 13 {
    assert(bexec2(tid) =~= l.subrange(0, 13));
    bexec2_queue(tid);
    fifo_queue_prefix_preserved(bexec2(tid), l, i);
  } else {
    bextexec_queue(tid, k, i - 1);
    assert(l[i - 1] == idle_tick()[(i - 14) % 5]);
    assert(ids(Seq::empty()) =~= Seq::<TID>::empty());
    assert(fifo_queue_at(l, i) =~= Seq::empty());
  }
}

proof fn last_begin_before(l: Log, i: int)
  requires
    i < l.len(),
  ensures
    i >= 0 ==> find_last_tick_begin(l, i) <= i,
  decreases (if i >= 0 { i + 1 } else { 0 }),
{
  reveal_with_fuel(find_last_tick_begin, 2);
  if i > 0 { last_begin_before(l, i - 1); }
}

proof fn no_polls(l: Log, start: int, end: int)
  requires
    0 <= start <= end <= l.len(),
    forall |i: int| start <= i < end ==> !#[trigger] is_poll_task_at(l, i),
  ensures
    count_poll_tasks_in_range(l, start, end) == 0,
  decreases end - start,
{
  if start < end { no_polls(l, start + 1, end); }
}

proof fn bextexec_quiet(tid: TID, k: nat)
  ensures
    quiet_events(bextexec(tid, k)),
    count_poll_tasks_in_range(bextexec(tid, k), 0, bextexec(tid, k).len() as int) <= 2,
{
  let l = bextexec(tid, k);
  bextexec_flags(tid, k);
  bexec2_idx(tid);
  let end = l.len() as int;
  assert forall |i: int| 0 <= i < end implies ({
    let e = #[trigger] l[i];
    &&& !is_look_first(e)
    &&& is_poll_task(e) ==> !get_poll_yielded(e) && get_poll_result(e) != PollResult::<()>::Invalid
    &&& is_take_global(e) && get_global_entry(e) is Some ==>
      get_global_entry(e)->0.how is Spawned
  }) by {
    if i < 13 { assert(l[i] == bexec2(tid)[i]); } else { assert(l[i] == idle_tick()[(i - 13) % 5]); }
  }
  polls_split(l, 0, 2, end);
  polls_split(l, 3, 10, end);
  no_polls(l, 0, 2);
  no_polls(l, 3, 10);
  no_polls(l, 11, end);
  assert(is_poll_task_at(l, 2) && is_poll_task_at(l, 10));
}

#[verifier::rlimit(40)]
pub proof fn bextexec_inv(tid: TID, k: nat, c: Numbers)
  requires
    c.fair(),
  ensures
    executor_inv(bextexec(tid, k), c),
{
  let l = bextexec(tid, k);
  bextexec_flags(tid, k);
  bexec2_idx(tid);
  let begins = |i: int| is_tick_begin_at(l, i);
  let ends = |i: int| is_tick_end_at(l, i);
  // Around the end of a tick: the look before it, the park before that.
  assert forall |i: int| #[trigger] is_tick_end_at(l, i) implies ({
    let p = if i == 12 { 9 } else { i - 2 };
    &&& is_take_global_at(l, i - 1) && !is_tick_begin_at(l, i - 1) && !is_tick_begin_at(l, i)
    &&& is_park_at(l, p) && 0 <= p
    &&& i == 12 ==> !is_tick_begin_at(l, 10)
  }) by {
    if i < 13 {
      bexec2_flags(tid, i);
      assert(l[i] == bexec2(tid)[i]);
    } else {
      let off = (i - 13) % 5;
      assert(l[i] == idle_tick()[off]);
      assert(off == 4);
      assert((i - 1 - 13) % 5 == 3 && (i - 2 - 13) % 5 == 2 && i >= 17);
      assert(l[i - 1] == idle_tick()[3] && l[i - 2] == idle_tick()[2]);
    }
  }
  let fifo = fifo_task_selection();
  assert forall |i: int| #[trigger] (fifo.acceptance)(l, i) implies (fifo.validity)(l, i) by {
    assert(is_poll_task_at(l, i));
    bextexec_queue(tid, k, i);
    assert(l[i] == bexec2(tid)[i]);
    assert(fifo_queue_at(l, i)[0] == tid);
  }
  let valid = valid_task_polling();
  assert forall |i: int| #[trigger] (valid.acceptance)(l, i) implies (valid.validity)(l, i) by {
    assert(is_poll_task_at(l, i));
    assert(l[i] == bexec2(tid)[i]);
    assert(l[1] == bexec2(tid)[1]);
    assert(get_joined(l[1])[0] == new_task(tid));
    assert(spawns(l[1], tid));
    assert forall |j: int| 0 <= j < i implies !(is_poll_task_at(l, j)
      && get_poll_result(#[trigger] l[j]) == PollResult::<()>::Ready(())) by {
      if is_poll_task_at(l, j) { assert(l[j] == bexec2(tid)[j]); }
    }
  }
  let parks = tick_has_park::tick_has_park();
  assert forall |i: int| #[trigger] (parks.acceptance)(l, i) implies (parks.validity)(l, i) by {
    assert(is_tick_end_at(l, i));
    let p = if i == 12 { 9 } else { i - 2 };
    assert(is_park_at(l, p));
    assert(no_tick_begin_between(l, p, i));
  }
  let looks = tick_looks_at_global(c.per_tick);
  assert forall |i: int| #[trigger] (looks.acceptance)(l, i) implies (looks.validity)(l, i) by {
    assert(is_tick_end_at(l, i));
    bextexec_queue(tid, k, i);
    bexec2_flags(tid, i);
    if i < 13 { assert(l[i] == bexec2(tid)[i]); }
    last_begin_before(l, i - 1);
    assert(is_take_global_at(l, i - 1));
  }
  bextexec_quiet(tid, k);
  quiet_looks_first(l, c);
  let runs = tick_polls_if_runnable::tick_polls_if_runnable();
  assert forall |i: int| #[trigger] (runs.acceptance)(l, i) implies
    exists |j: int| #![trigger (runs.fulfillment)(l, i, j)]
      j > i && (runs.fulfillment)(l, i, j) && (runs.timely)(l, i, j) by {
    assert(is_tick_begin_at(l, i));
    bextexec_queue(tid, k, i);
    if i < 13 { assert(l[i] == bexec2(tid)[i]); }
    assert(fifo_queue_at(l, i).len() == 0);
  }
}

pub proof fn bextexec_progress(tid: TID, k: nat, c: Numbers)
  requires
    c.fair(),
    k >= 1,
  ensures
    crate::executor::executor_progress(bextexec(tid, (k - 1) as nat), bextexec(tid, k), c),
{
  let l1 = bextexec(tid, (k - 1) as nat);
  let l = bextexec(tid, k);
  let n = l1.len() as int;
  bextexec_inv(tid, k, c);
  assert(l1 =~= l.subrange(0, n));
  assert(forall |i: int| 0 <= i < 5 ==> #[trigger] l[n + i] == idle_tick()[i]);
  assert(l[n] == idle_tick()[0] && l[n + 4] == idle_tick()[4]);
  assert forall |i: int| n < i < l.len() - 1 implies
    !#[trigger] is_tick_begin_at(l, i) && !is_tick_end_at(l, i) by {
    assert(l[n + (i - n)] == idle_tick()[i - n]);
  }
}

/// One more idle tick, with its two looks that find nothing.
proof fn idle_tick_agrees(l1: Log, g1: GlobalLog)
  requires
    logs_agree(l1, g1),
  ensures
    logs_agree(l1 + idle_tick(), g1 + two_empty()),
{
  let (l, g) = (l1 + idle_tick(), g1 + two_empty());
  let (n, m) = (l1.len() as int, g1.len() as int);
  assert(l[n] == idle_tick()[0] && l[n + 1] == idle_tick()[1] && l[n + 2] == idle_tick()[2]
    && l[n + 3] == idle_tick()[3] && l[n + 4] == idle_tick()[4]);
  looks_step(l, n); looks_step(l, n + 1); looks_step(l, n + 2); looks_step(l, n + 3); looks_step(l, n + 4);
  assert(l.take(n) =~= l1 && l.take(n + 5) =~= l);
  assert(g[m] == two_empty()[0] && g[m + 1] == two_empty()[1]);
  global_looks_step(g, m); global_looks_step(g, m + 1);
  assert(g.take(m) =~= g1 && g.take(m + 2) =~= g);
}

proof fn two_empty_facts(g1: GlobalLog)
  requires
    first_in_first_out(g1),
    global_queue(g1) =~= Seq::empty(),
  ensures
    first_in_first_out(g1 + two_empty()),
    global_queue(g1 + two_empty()) =~= Seq::empty(),
{
  let g = g1 + two_empty();
  let m = g1.len() as int;
  assert(g[m] == two_empty()[0] && g[m + 1] == two_empty()[1]);
  assert(g1 =~= g.take(m));
  global_queue_prefix(g1, g, m);
  assert(global_queue_at(g, m + 1) =~= Seq::empty());
  assert(global_queue_at(g, m + 2) =~= Seq::empty());
  assert forall |i: int| #![trigger g[i]] 0 <= i < g.len() implies match g[i] {
    GlobalEvent::Waking(_) | GlobalEvent::Joined(_) => true,
    GlobalEvent::Taken(entry) => global_queue_at(g, i).len() > 0 && global_queue_at(g, i)[0] == entry,
    GlobalEvent::FoundEmpty => global_queue_at(g, i).len() == 0,
  } by {
    if i < m {
      assert(g[i] == g1[i]);
      global_queue_prefix(g1, g, i);
    }
  }
}

pub proof fn bextglob_facts(tid: TID, k: nat)
  ensures
    first_in_first_out(bextglob(tid, k)),
    global_queue(bextglob(tid, k)) =~= Seq::empty(),
    logs_agree(bextexec(tid, k), bextglob(tid, k)),
  decreases k,
{
  hide(logs_agree);
  hide(first_in_first_out);
  if k == 0 {
    bglob_queue(tid);
    blogs_agree(tid);
  } else {
    let before = (k - 1) as nat;
    bextglob_facts(tid, before);
    idle_tick_agrees(bextexec(tid, before), bextglob(tid, before));
    two_empty_facts(bextglob(tid, before));
  }
}

pub proof fn bext_queue_logs(s: ComposedState, tid: TID, k: nat)
  requires
    s.executor_log == bextexec(tid, k),
    s.global_log == bextglob(tid, k),
  ensures
    queue_logs_agree(s),
{
  hide(quiet_events);
  hide(queue_logs_agree);
  hide(logs_agree);
  hide(first_in_first_out);
  bextglob_facts(tid, k);
  bextexec_quiet(tid, k);
  queue_logs_agree_quiet(s);
}

pub proof fn bext_queue_env(s: ComposedState, tid: TID, k: nat)
  requires
    s.executor_log == bextexec(tid, k),
    s.global_log == bextglob(tid, k),
    s.max_local_q >= 1,
  ensures
    tid_unique(s.executor_log, tid),
    queue_length_bounded(s),
    global_queue_bounded(s, tid),
{
  let l = s.executor_log;
  bextexec_flags(tid, k);
  bexec2_idx(tid);
  assert(global_queue(s.global_log) =~= Seq::empty()) by { bextglob_facts(tid, k); }
  assert forall |i: int| 0 <= i <= l.len() implies #[trigger] fifo_queue_at(l, i).len() <= 1 by {
    bextexec_queue(tid, k, i);
  }
  assert forall |i: int| 0 <= i < l.len() && spawns(#[trigger] l[i], tid) implies i == 1 by {
    if i < 13 {
      assert(l[i] == bexec2(tid)[i]);
      if i == 9 { assert(get_joined(l[9]) == seq![woken(tid)]); }
    } else {
      assert(l[i] == idle_tick()[(i - 13) % 5]);
    }
  }
}

pub proof fn bext_poll_facts(tid: TID, k: nat)
  ensures
    has_poll_for_id(bextexec(tid, k), tid),
    is_poll_ready_for_id_at(bextexec(tid, k), 10, tid),
    task_polled_to_ready(bextexec(tid, k), tid),
    !last_poll_is_pending(bextexec(tid, k), tid),
    polls_only(bextexec(tid, k), tid),
{
  let l = bextexec(tid, k);
  bextexec_flags(tid, k);
  bexec2_idx(tid);
  assert(l[10] == bexec2(tid)[10] && l[2] == bexec2(tid)[2]);
  assert(is_poll_task_for_id_at(l, 10, tid));
  last_poll_idx_properties(l, tid);
  let last = last_poll_idx_for_id(l, tid);
  assert(is_poll_task_at(l, last));
}

pub proof fn bext_parks(tid: TID, k: nat)
  requires
    k >= 1,
  ensures
    crate::composed::spec::alignment::count_park_events_in(
      bextexec(tid, k), bextexec(tid, (k - 1) as nat).len() as int, bextexec(tid, k).len() as int) == 1,
{
  let l = bextexec(tid, k);
  let n = bextexec(tid, (k - 1) as nat).len() as int;
  assert(l[n + 2] == idle_tick()[2]);
  assert forall |i: int| n <= i < l.len() && i != n + 2 implies !#[trigger] is_park_at(l, i) by {
    assert(l[i] == idle_tick()[i - n]);
  }
  one_park(l, n, l.len() as int, n + 2);
}

}
