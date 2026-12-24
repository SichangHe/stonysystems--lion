use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use crate::composed::proof::example::*;
#[cfg(verus_keep_ghost)]
use crate::composed::spec::{alignment::*, assumptions::*, theorem::*};
use crate::composed::spec::runtime::*;
#[cfg(verus_keep_ghost)]
use crate::composed::spec::state::*;
use crate::composed::spec::types::TaskId;
#[cfg(verus_keep_ghost)]
use crate::composed::spec::wakes::*;
#[cfg(verus_keep_ghost)]
use crate::executor::{executor_progress, is_complete_tick_cycle};
#[cfg(verus_keep_ghost)]
use crate::executor::invariants::{
  executor_inv, fifo_task_selection::*, tick_has_all_turns::*, tick_has_park, tick_polls_if_runnable, valid_task_polling::*,
};
#[cfg(verus_keep_ghost)]
use crate::executor::proof::{local_wait::last_poll_idx_properties, progress::polls_prefix_eq};
use crate::executor::spec::events::*;
use crate::executor::spec::log::{Log as ExecutorLog, *};
use crate::executor::spec::types::{PollResult, TaskView};
#[cfg(verus_keep_ghost)]
use crate::framework::{action_safety::*, local_liveness::*, module_spec::*};
#[cfg(verus_keep_ghost)]
use crate::reactor::{
  invariants::*, is_complete_park_cycle, proof::round_extension::count_get_current_time_in_range, reactor_progress,
};
use crate::reactor::spec::{events as re, log as rl, types::IoResultView};
#[cfg(verus_keep_ghost)]
use crate::utilities::invariants::{resource_ownership::*, wakeup_guarantee::*};
use crate::utilities::spec::{events as ue, log as ul};

// A whole run that keeps to everything that the theorem assumes. So the assumptions do not contradict each other.
//
// It starts from `two_workers`: worker 0 hangs in the middle of a tick all along. The ticks of worker 1:
//   1. It takes the new task and polls it. The task sets a timer for millisecond 2. The clock shows 1.
//   2. Nothing to do. The clock shows 1 again.
//   3. The clock shows 2, and the timer wakes the task. The rest of the tick polls it, and it is finished.
//   4 and later: nothing to do, and the clock stands still.

verus! {

// === The logs after n ticks ===

pub open spec fn tick_begins() -> ExecutorEvent { ExecutorEvent::Inbound(InboundCall::Tick { result: None }) }

pub open spec fn tick_ends() -> ExecutorEvent { ExecutorEvent::Inbound(InboundCall::Tick { result: Some(()) }) }

pub open spec fn sleeps() -> ExecutorEvent { ExecutorEvent::Outbound(OutboundCall::Park) }

pub open spec fn nothing_there() -> ExecutorEvent { ExecutorEvent::Queue(QueueEvent::FoundEmpty) }

pub open spec fn polled(tid: TaskId, result: PollResult<()>) -> ExecutorEvent {
  ExecutorEvent::Outbound(OutboundCall::PollTask { task_id: tid, task: Some(TaskView { id: tid }), result, consumed: 1 })
}

pub open spec fn joined(tid: TaskId, how: How) -> QueueEvent {
  QueueEvent::Joined(Joined { id: tid, how })
}

/// What worker 1 logs in its n-th tick. The first one is tick 1.
pub open spec fn nth_tick(tid: TaskId, n: nat) -> ExecutorLog {
  if n == 1 {
    seq![
      tick_begins(), ExecutorEvent::Queue(joined(tid, How::Spawned)), polled(tid, PollResult::Pending), nothing_there(),
      sleeps(), nothing_there(), tick_ends(),
    ]
  } else if n == 3 {
    seq![
      tick_begins(), nothing_there(), sleeps(), ExecutorEvent::Queue(QueueEvent::Waking(tid)),
      ExecutorEvent::Queue(joined(tid, How::Woken)), polled(tid, PollResult::Ready(())), nothing_there(), tick_ends(),
    ]
  } else {
    seq![tick_begins(), nothing_there(), sleeps(), nothing_there(), tick_ends()]
  }
}

pub open spec fn worker_log(tid: TaskId, n: nat) -> ExecutorLog
  decreases n,
{
  if n == 0 { seq![] } else { worker_log(tid, (n - 1) as nat) + nth_tick(tid, n) }
}

pub open spec fn queue_after(tid: TaskId, n: nat) -> Seq<QueueEvent> {
  if n < 3 {
    seq![joined(tid, How::Spawned)]
  } else {
    seq![joined(tid, How::Spawned), QueueEvent::Waking(tid), joined(tid, How::Woken)]
  }
}

pub open spec fn timer_set() -> re::ReactorEvent {
  re::ReactorEvent::Inbound(re::InboundCall::RegisterTimer { deadline: 2, waker: 3, result: Some(IoResultView::Ok(7)) })
}

pub open spec fn timer_wake() -> re::ReactorEvent {
  re::ReactorEvent::Outbound(re::OutboundCall::WakeTask { waker: 3, source_rid: 7 })
}

pub open spec fn round_begins() -> re::ReactorEvent {
  re::ReactorEvent::Inbound(re::InboundCall::Park { timeout: None, result: None })
}

pub open spec fn round_ends() -> re::ReactorEvent {
  re::ReactorEvent::Inbound(re::InboundCall::Park { timeout: None, result: Some(IoResultView::Ok(())) })
}

pub open spec fn clock_shows(ms: int) -> re::ReactorEvent {
  re::ReactorEvent::Outbound(re::OutboundCall::GetCurrentTime { timestamp: ms })
}

pub open spec fn no_events() -> re::ReactorEvent {
  re::ReactorEvent::Outbound(re::OutboundCall::PollEvents { timeout: None, result: IoResultView::Ok(0) })
}

/// What its reactor logs in that tick.
pub open spec fn nth_round(n: nat) -> rl::Log {
  if n == 1 {
    seq![timer_set(), round_begins(), clock_shows(1), no_events(), round_ends()]
  } else if n == 2 {
    seq![round_begins(), clock_shows(1), no_events(), round_ends()]
  } else if n == 3 {
    seq![round_begins(), clock_shows(2), no_events(), timer_wake(), round_ends()]
  } else {
    seq![round_begins(), clock_shows(2), no_events(), round_ends()]
  }
}

pub open spec fn reactor_after(n: nat) -> rl::Log
  decreases n,
{
  if n == 0 { seq![] } else { reactor_after((n - 1) as nat) + nth_round(n) }
}

pub open spec fn first_poll() -> ul::Log {
  seq![
    ue::UtilityEvent::Inbound(ue::InboundCall::Poll { result: None }),
    ue::UtilityEvent::Outbound(ue::OutboundCall::RegisterTimer { resource_id: 7, deadline: 2 }),
    ue::UtilityEvent::Inbound(ue::InboundCall::Poll { result: Some(ue::PollResult::Pending) }),
  ]
}

pub open spec fn both_polls() -> ul::Log {
  first_poll() + seq![
    ue::UtilityEvent::Inbound(ue::InboundCall::Poll { result: None }),
    ue::UtilityEvent::Inbound(ue::InboundCall::Poll { result: Some(ue::PollResult::Ready) }),
  ]
}

pub open spec fn tasks_after(tid: TaskId, n: nat) -> Map<TaskId, ul::Log> {
  if n == 0 {
    Map::empty()
  } else {
    Map::empty().insert(tid, if n < 3 { first_poll() } else { both_polls() })
  }
}

pub open spec fn logs_after(tid: TaskId, n: nat) -> WorkerLogs {
  WorkerLogs {
    queue: queue_after(tid, n),
    worker: worker_log(tid, n),
    reactor: reactor_after(n),
    tasks: tasks_after(tid, n),
    others: Map::empty(),
  }
}

pub open spec fn state_after(tid: TaskId, limits: Limits, n: nat) -> RuntimeState {
  RuntimeState { workers: two_workers(tid, limits).workers.update(1, logs_after(tid, n)), limits }
}

/// The limits that this run needs. A tick has two turns at least, or its log would look otherwise.
pub open spec fn enough_for_the_run(limits: Limits) -> bool {
  limits.per_tick >= 2 && limits.max_local_q >= 1 && limits.max_polls >= 2 && limits.max_timer_rounds >= 3
}

// === The worker's log keeps to the rules of the executor ===

pub proof fn last_begin_is(l: ExecutorLog, begin: int, i: int)
  requires
    0 <= begin <= i < l.len(),
    is_tick_begin_at(l, begin),
    forall |k: int| begin < k <= i ==> !#[trigger] is_tick_begin_at(l, k),
  ensures
    find_last_tick_begin(l, i) == begin,
  decreases i,
{
  if i > begin {
    assert(!is_tick_begin_at(l, i));
    last_begin_is(l, begin, i - 1);
  }
}

pub proof fn last_begin_prefix(a: ExecutorLog, b: ExecutorLog, i: int)
  requires
    is_prefix_of(a, b),
    -1 <= i < a.len(),
  ensures
    find_last_tick_begin(a, i) == find_last_tick_begin(b, i),
    find_last_tick_begin(a, i) <= i || i < 0,
  decreases (if i >= 0 { i + 1 } else { 0 }),
{
  if i >= 0 {
    assert(a[i] == b[i]);
    last_begin_prefix(a, b, i - 1);
  }
}

/// One more tick, which begins with an empty queue, sleeps at `park`, and finds nothing at `empty`.
#[verifier::rlimit(60)]
pub proof fn one_more_tick(l: ExecutorLog, l2: ExecutorLog, per_tick: nat, park: int, empty: int)
  requires
    executor_inv(l, per_tick),
    is_prefix_of(l, l2),
    is_complete_tick_cycle(l2, l.len() as int, l2.len() as int),
    fifo_queue_at(l2, l.len() as int).len() == 0,
    l.len() < park < l2.len() - 1 && is_park_at(l2, park),
    l.len() < empty < l2.len() - 1 && is_found_empty_at(l2, empty),
    forall |i: int| l.len() <= i && #[trigger] is_poll_task_at(l2, i) ==>
      (fifo_task_selection().validity)(l2, i) && (valid_task_polling().validity)(l2, i),
    forall |i: int| l.len() <= i && #[trigger] is_found_empty_at(l2, i) ==> fifo_queue_at(l2, i).len() == 0,
  ensures
    executor_progress(l, l2, per_tick),
{
  let n = l.len() as int;
  assert forall |i: int| 0 <= i < n implies l[i] == #[trigger] l2[i] by { }
  assert forall |k: int| n < k < l2.len() implies !#[trigger] is_tick_begin_at(l2, k) by {
    if k == l2.len() - 1 { assert(is_tick_end_at(l2, k)); }
  }
  assert forall |k: int| n <= k && #[trigger] is_tick_end_at(l2, k) implies k == l2.len() - 1 by {
    assert(is_tick_begin_at(l2, n));
    if n < k < l2.len() - 1 { assert(!is_tick_begin_at(l2, k)); }
  }
  let fifo = fifo_task_selection();
  assert forall |i: int| #[trigger] (fifo.acceptance)(l2, i) implies (fifo.validity)(l2, i) by {
    assert(is_poll_task_at(l2, i));
    if i < n {
      assert(l[i] == l2[i]);
      assert((fifo.acceptance)(l, i));
      assert((fifo.validity)(l, i));
      poll_ok_prefix(l, l2, i, get_poll_task_id(l[i]), get_poll_consumed(l[i]));
    }
  }
  let valid = valid_task_polling();
  assert forall |i: int| #[trigger] (valid.acceptance)(l2, i) implies (valid.validity)(l2, i) by {
    assert(is_poll_task_at(l2, i));
    if i < n {
      assert(l[i] == l2[i]);
      assert((valid.acceptance)(l, i));
      assert((valid.validity)(l, i));
      let tid = get_poll_task_id(l[i]);
      returned_ready_prefix(l, l2, i, tid);
      let j = choose |j: int| #![trigger l[j]] 0 <= j < i && j < l.len() && spawns(l[j], tid);
      assert(spawns(l2[j], tid));
    }
  }
  let parks = tick_has_park::tick_has_park();
  assert forall |i: int| #[trigger] (parks.acceptance)(l2, i) implies (parks.validity)(l2, i) by {
    assert(is_tick_end_at(l2, i));
    if i < n {
      assert(l[i] == l2[i]);
      assert((parks.acceptance)(l, i));
      assert((parks.validity)(l, i));
      let p = choose |p: int| #![auto] 0 <= p < i && is_park_at(l, p) && no_tick_begin_between(l, p, i);
      assert(is_park_at(l2, p));
      assert forall |k: int| p < k <= i implies !is_tick_begin_at(l2, k) by { assert(!is_tick_begin_at(l, k)); }
    } else {
      assert(is_tick_end_at(l2, i));
      assert(i == l2.len() - 1);
      assert(no_tick_begin_between(l2, park, i));
    }
  }
  let finds = finds_what_waits();
  assert forall |i: int| #[trigger] (finds.acceptance)(l2, i) implies (finds.validity)(l2, i) by {
    assert(is_found_empty_at(l2, i));
    if i < n {
      assert(l[i] == l2[i]);
      assert((finds.acceptance)(l, i));
      assert((finds.validity)(l, i));
      fifo_queue_prefix_preserved(l, l2, i);
    }
  }
  let turns = tick_has_all_turns(per_tick);
  assert forall |i: int| #[trigger] (turns.acceptance)(l2, i) implies (turns.validity)(l2, i) by {
    if i < n {
      assert(l[i] == l2[i]);
      assert((turns.acceptance)(l, i));
      assert((turns.validity)(l, i));
      last_begin_prefix(l, l2, i);
      let begin = find_last_tick_begin(l, i);
      if finds_empty_between(l, begin, i) {
        let p = choose |p: int| begin <= p < i && #[trigger] is_found_empty_at(l, p);
        assert(is_found_empty_at(l2, p));
      } else if begin >= 0 {
        polls_prefix_eq(l, l2, begin, i);
      }
    } else {
      assert(is_tick_end_at(l2, i));
      assert(i == l2.len() - 1);
      last_begin_is(l2, n, i);
      assert(is_found_empty_at(l2, empty));
    }
  }
  let runs = tick_polls_if_runnable::tick_polls_if_runnable();
  assert forall |i: int| #[trigger] (runs.acceptance)(l2, i) implies
    exists |j: int| #![trigger (runs.fulfillment)(l2, i, j)]
      j > i && (runs.fulfillment)(l2, i, j) && (runs.timely)(l2, i, j) by {
    assert(is_tick_begin_at(l2, i));
    if i < n {
      has_live_entry_prefix(l, l2, i);
      assert((runs.acceptance)(l, i));
      let j = choose |j: int| #![trigger (runs.fulfillment)(l, i, j)]
        j > i && (runs.fulfillment)(l, i, j) && (runs.timely)(l, i, j);
      assert((runs.fulfillment)(l2, i, j));
      assert forall |k: int| i < k < j implies !#[trigger] is_tick_end_at(l2, k) by { assert(!is_tick_end_at(l, k)); }
    } else {
      assert(i == n);
    }
  }
}

/// Where the polls are, and what is where.
spec fn worker_log_ok(tid: TaskId, n: nat) -> bool {
  let l = worker_log(tid, n);
  &&& n == 0 ==> l.len() == 0
  &&& n >= 1 ==> l.len() >= 7 && l[1] == ExecutorEvent::Queue(joined(tid, How::Spawned))
        && l[2] == polled(tid, PollResult::Pending)
  &&& n == 1 ==> l.len() == 7
  &&& n == 2 ==> l.len() == 12
  &&& n >= 3 ==> l.len() >= 20 && l[17] == polled(tid, PollResult::Ready(()))
  &&& forall |i: int| #[trigger] is_poll_task_at(l, i) ==> n >= 1 && i == 2 || n >= 3 && i == 17
  &&& fifo_queue_at(l, l.len() as int).len() == 0
}

#[verifier::rlimit(80)]
proof fn worker_log_grows(tid: TaskId, n: nat, per_tick: nat)
  requires
    n >= 1,
    worker_log_ok(tid, (n - 1) as nat),
    executor_inv(worker_log(tid, (n - 1) as nat), per_tick),
  ensures
    worker_log_ok(tid, n),
    executor_progress(worker_log(tid, (n - 1) as nat), worker_log(tid, n), per_tick),
{
  let l = worker_log(tid, (n - 1) as nat);
  let l2 = worker_log(tid, n);
  let t = nth_tick(tid, n);
  let m = l.len() as int;
  assert(l2 == l + t);
  assert forall |i: int| 0 <= i < m implies l[i] == #[trigger] l2[i] by { }
  assert forall |i: int| 0 <= i < t.len() implies l2[m + i] == #[trigger] t[i] by { }
  assert forall |i: int| m <= i < l2.len() implies #[trigger] l2[i] == t[i - m] by { }
  assert(is_prefix_of(l, l2)) by { assert(l =~= l2.subrange(0, m)); }
  fifo_queue_prefix_preserved(l, l2, m);
  let q0 = fifo_queue_at(l2, m);
  assert(q0 =~= seq![]);
  assert(l2[m] == t[0] && l2[m + 1] == t[1] && l2[m + 2] == t[2] && l2[m + 3] == t[3] && l2[m + 4] == t[4]);
  assert(fifo_queue_at(l2, m + 1) =~= seq![]);
  assert forall |i: int| #[trigger] is_poll_task_at(l2, i) implies n >= 1 && i == 2 || n >= 3 && i == 17 by {
    if i < m { assert(is_poll_task_at(l, i)); } else { assert(l2[i] == t[i - m]); }
  }
  assert(is_complete_tick_cycle(l2, m, l2.len() as int)) by {
    assert(l2[l2.len() - 1] == t[t.len() - 1]);
    assert forall |k: int| m < k < l2.len() - 1 implies
      !#[trigger] is_tick_begin_at(l2, k) && !is_tick_end_at(l2, k) by { assert(l2[k] == t[k - m]); }
  }
  if n == 1 {
    assert(l2[5] == t[5] && l2[6] == t[6]);
    assert(fifo_queue_at(l2, 2) =~= seq![tid]);
    assert(fifo_queue_at(l2, 3) =~= seq![]);
    assert(fifo_queue_at(l2, 4) =~= seq![]);
    assert(fifo_queue_at(l2, 5) =~= seq![]);
    assert(fifo_queue_at(l2, 6) =~= seq![]);
    assert(fifo_queue_at(l2, 7) =~= seq![]);
    assert(poll_ok_at(l2, 2, tid, 1));
    assert(spawns(l2[1], tid));
    assert(tid_was_spawned_before(l2, 2, tid));
    assert(!tid_returned_ready_before(l2, 2, tid));
    one_more_tick(l, l2, per_tick, 4, 3);
  } else if n == 3 {
    assert(m == 12);
    assert(l2[17] == t[5] && l2[18] == t[6] && l2[19] == t[7]);
    assert(fifo_queue_at(l2, 14) =~= seq![]);
    assert(fifo_queue_at(l2, 15) =~= seq![]);
    assert(fifo_queue_at(l2, 16) =~= seq![]);
    assert(fifo_queue_at(l2, 17) =~= seq![tid]);
    assert(fifo_queue_at(l2, 18) =~= seq![]);
    assert(fifo_queue_at(l2, 19) =~= seq![]);
    assert(fifo_queue_at(l2, 20) =~= seq![]);
    assert(poll_ok_at(l2, 17, tid, 1));
    assert(l2[1] == l[1] && l2[2] == l[2]);
    assert(spawns(l2[1], tid));
    assert(tid_was_spawned_before(l2, 17, tid));
    assert(!tid_returned_ready_before(l2, 17, tid)) by {
      assert forall |j: int| 0 <= j < 17 && is_poll_task_at(l2, j) implies
        get_poll_result(#[trigger] l2[j]) == PollResult::<()>::Pending by { assert(j == 2); }
    }
    one_more_tick(l, l2, per_tick, 14, 13);
  } else {
    assert(fifo_queue_at(l2, m + 2) =~= seq![]);
    assert(fifo_queue_at(l2, m + 3) =~= seq![]);
    assert(fifo_queue_at(l2, m + 4) =~= seq![]);
    assert(fifo_queue_at(l2, m + 5) =~= seq![]);
    one_more_tick(l, l2, per_tick, m + 2, m + 1);
  }
}

proof fn worker_log_rules(tid: TaskId, n: nat, per_tick: nat)
  ensures
    worker_log_ok(tid, n),
    executor_inv(worker_log(tid, n), per_tick),
  decreases n,
{
  if n > 0 {
    worker_log_rules(tid, (n - 1) as nat, per_tick);
    worker_log_grows(tid, n, per_tick);
  }
}

// What the logs count.

pub proof fn copied_of_both(a: ExecutorLog, b: ExecutorLog)
  ensures
    copied(a + b) == copied(a) + copied(b),
    n_taken(a + b) == n_taken(a) + n_taken(b),
  decreases b.len(),
{
  if b.len() == 0 {
    assert(a + b =~= a);
    assert(copied(a) + copied(b) =~= copied(a));
  } else {
    assert((a + b).drop_last() =~= a + b.drop_last());
    copied_of_both(a, b.drop_last());
    assert(copied(a + b) =~= copied(a) + copied(b));
  }
}

pub proof fn polls_of_both(a: ExecutorLog, b: ExecutorLog, tid: TaskId)
  ensures
    count_polls_for_tid(a + b, tid) == count_polls_for_tid(a, tid) + count_polls_for_tid(b, tid),
  decreases b.len(),
{
  if b.len() == 0 {
    assert(a + b =~= a);
  } else {
    let (s, last) = (a + b, b.len() - 1);
    assert(s.subrange(0, s.len() - 1) =~= a + b.subrange(0, last));
    assert(s[s.len() - 1] == b[last]);
    polls_of_both(a, b.subrange(0, last), tid);
  }
}

#[verifier::rlimit(60)]
proof fn tick_counts(tid: TaskId, n: nat)
  requires
    n >= 1,
  ensures
    copied(nth_tick(tid, n)) == if n == 1 {
      seq![joined(tid, How::Spawned)]
    } else if n == 3 {
      seq![QueueEvent::Waking(tid), joined(tid, How::Woken)]
    } else {
      seq![]
    },
    n_taken(nth_tick(tid, n)) == if n == 1 || n == 3 { 1nat } else { 0 },
    count_polls_for_tid(nth_tick(tid, n), tid) == if n == 1 || n == 3 { 1nat } else { 0 },
{
  let t = nth_tick(tid, n);
  counts_step(t, tid, 0);
  counts_step(t, tid, 1);
  counts_step(t, tid, 2);
  counts_step(t, tid, 3);
  counts_step(t, tid, 4);
  if n == 1 || n == 3 {
    counts_step(t, tid, 5);
    counts_step(t, tid, 6);
  }
  if n == 3 { counts_step(t, tid, 7); }
  assert(t.take(0) =~= seq![]);
  assert(t.take(t.len() as int) =~= t);
  assert(copied(t) =~= if n == 1 {
    seq![joined(tid, How::Spawned)]
  } else if n == 3 {
    seq![QueueEvent::Waking(tid), joined(tid, How::Woken)]
  } else {
    seq![]
  });
}

pub proof fn counts_step(t: ExecutorLog, tid: TaskId, i: int)
  requires
    0 <= i < t.len(),
  ensures
    copied(t.take(i + 1)) == if is_news(t[i]) { copied(t.take(i)).push(t[i]->Queue_0) } else { copied(t.take(i)) },
    n_taken(t.take(i + 1)) == n_taken(t.take(i)) + if is_poll_task(t[i]) { get_poll_consumed(t[i]) } else { 0 },
    count_polls_for_tid(t.take(i + 1), tid)
      == count_polls_for_tid(t.take(i), tid) + if is_poll_task_for_id_at(t, i, tid) { 1nat } else { 0 },
{
  let a = t.take(i + 1);
  assert(a.drop_last() =~= t.take(i));
  assert(a.subrange(0, a.len() - 1) =~= t.take(i));
  assert(a.last() == t[i]);
}

proof fn worker_log_counts(tid: TaskId, n: nat)
  ensures
    copied(worker_log(tid, n)) == if n == 0 { seq![] } else { queue_after(tid, n) },
    n_taken(worker_log(tid, n)) == if n == 0 { 0nat } else if n < 3 { 1 } else { 2 },
    count_polls_for_tid(worker_log(tid, n), tid) == if n == 0 { 0nat } else if n < 3 { 1 } else { 2 },
  decreases n,
{
  if n > 0 {
    let before = (n - 1) as nat;
    worker_log_counts(tid, before);
    tick_counts(tid, n);
    copied_of_both(worker_log(tid, before), nth_tick(tid, n));
    polls_of_both(worker_log(tid, before), nth_tick(tid, n), tid);
    assert(copied(worker_log(tid, n)) =~= queue_after(tid, n));
  }
}

// === The reactor's log keeps to the rules of the reactor ===

/// The only events after the first.
spec fn is_plain(e: re::ReactorEvent) -> bool {
  e == round_begins() || e == round_ends() || e == clock_shows(1) || e == clock_shows(2) || e == no_events() || e == timer_wake()
}

spec fn plain_log(l: rl::Log) -> bool {
  &&& l.len() >= 1 && l[0] == timer_set()
  &&& forall |i: int| 1 <= i < l.len() ==> is_plain(#[trigger] l[i])
}

pub open spec fn park_rules(l: rl::Log) -> bool {
  action_safety_satisfied(park_has_timestamp::park_has_timestamp(), l) && action_safety_satisfied(park_poll_once::park_poll_once(), l)
}

pub proof fn park_start_prefix(a: rl::Log, b: rl::Log, i: int)
  requires
    rl::is_prefix_of(a, b),
    0 <= i <= a.len(),
  ensures
    rl::current_park_start(a, i) == rl::current_park_start(b, i),
    rl::current_park_start(a, i) <= i,
  decreases i,
{
  if i > 0 {
    assert(a[i - 1] == b[i - 1]);
    park_start_prefix(a, b, i - 1);
  }
}

pub proof fn poll_events_prefix(a: rl::Log, b: rl::Log, start: int, end: int)
  requires
    rl::is_prefix_of(a, b),
    0 <= start,
    end <= a.len(),
  ensures
    park_poll_once::count_poll_events_in_range(a, start, end) == park_poll_once::count_poll_events_in_range(b, start, end),
  decreases end - start,
{
  if start < end {
    assert(a[start] == b[start]);
    poll_events_prefix(a, b, start + 1, end);
  }
}

pub proof fn in_round_from(l: rl::Log, start: int, i: int)
  requires
    rl::is_park_begin_at(l, start),
    start < i <= l.len(),
    forall |k: int| start < k < i ==> !re::is_park_begin(#[trigger] l[k]) && !re::is_park_end(l[k]),
  ensures
    rl::current_park_start(l, i) == start,
  decreases i,
{
  if i > start + 1 {
    assert(!re::is_park_begin(l[i - 1]));
    in_round_from(l, start, i - 1);
  }
}

proof fn no_poll_events_counted(l: rl::Log, start: int, end: int)
  requires
    0 <= start,
    end <= l.len(),
    forall |k: int| start <= k < end ==> !re::is_poll_events(#[trigger] l[k]),
  ensures
    park_poll_once::count_poll_events_in_range(l, start, end) == 0,
  decreases end - start,
{
  if start < end {
    assert(!re::is_poll_events(l[start]));
    no_poll_events_counted(l, start + 1, end);
  }
}

/// One more round, from `start` to `end`. It looks at the clock, then asks for events, then may wake tasks.
#[verifier::rlimit(60)]
pub proof fn one_more_round(l: rl::Log, l2: rl::Log, start: int, end: int)
  requires
    park_rules(l),
    rl::is_prefix_of(l, l2),
    l.len() <= start,
    forall |i: int| l.len() <= i < start ==> !re::is_park_end(#[trigger] l2[i]),
    start + 3 <= end < l2.len(),
    l2[start] == round_begins(),
    re::is_get_current_time(l2[start + 1]),
    re::is_poll_events(l2[start + 2]),
    forall |i: int| start + 2 < i < end ==>
      !re::is_park_begin(#[trigger] l2[i]) && !re::is_park_end(l2[i]) && !re::is_poll_events(l2[i]),
    l2[end] == round_ends(),
    forall |i: int| end < i < l2.len() ==> !re::is_park_end(#[trigger] l2[i]),
  ensures
    park_rules(l2),
    is_complete_park_cycle(l2, start, end + 1),
{
  assert forall |i: int| 0 <= i < l.len() implies l[i] == #[trigger] l2[i] by { }
  in_round_from(l2, start, end);
  no_poll_events_counted(l2, start + 3, end);
  assert(park_poll_once::count_poll_events_in_range(l2, start + 2, end) == 1);
  assert(park_poll_once::count_poll_events_in_range(l2, start + 1, end) == 1);
  assert(park_poll_once::count_poll_events_in_range(l2, start, end) == 1);
  let stamp = park_has_timestamp::park_has_timestamp();
  assert forall |i: int| #[trigger] (stamp.acceptance)(l2, i) implies (stamp.validity)(l2, i) by {
    assert(rl::is_park_end_at(l2, i));
    if i < l.len() {
      assert(l[i] == l2[i]);
      assert((stamp.acceptance)(l, i));
      assert((stamp.validity)(l, i));
      park_start_prefix(l, l2, i);
      let j = choose |j: int| #![trigger l[j]] rl::current_park_start(l, i) < j < i && rl::is_get_current_time_at(l, j);
      assert(rl::is_get_current_time_at(l2, j) && l2[j] == l2[j]);
    } else {
      assert(i == end);
      assert(rl::is_get_current_time_at(l2, start + 1));
    }
  }
  let once = park_poll_once::park_poll_once();
  assert forall |i: int| #[trigger] (once.acceptance)(l2, i) implies (once.validity)(l2, i) by {
    assert(rl::is_park_end_at(l2, i));
    if i < l.len() {
      assert(l[i] == l2[i]);
      assert((once.acceptance)(l, i));
      assert((once.validity)(l, i));
      park_start_prefix(l, l2, i);
      poll_events_prefix(l, l2, rl::current_park_start(l, i), i);
    } else {
      assert(i == end);
    }
  }
}

proof fn plain_flags(l: rl::Log, i: int)
  requires
    plain_log(l),
  ensures
    rl::is_succ_register_timer_at(l, i) <==> i == 0,
    !rl::is_deregister_timer_at(l, i),
    !rl::is_succ_deregister_timer_at(l, i),
    !rl::io_syscall_registered_at(l, i),
    !rl::io_syscall_register_at(l, i),
    !rl::io_syscall_deregistered_at(l, i),
    !rl::is_succ_set_waker_at(l, i),
    !rl::is_io_event_ready_at(l, i),
    !rl::is_inbound_register_io_end_at(l, i),
    !rl::is_inbound_deregister_io_end_at(l, i),
    rl::is_wake_task_at(l, i) ==> l[i] == timer_wake() && i > 0,
    0 <= i < l.len() ==> (is_task_initiated_reactor_event(l[i]) <==> i == 0),
{
  if 1 <= i < l.len() { assert(is_plain(l[i])); }
}

proof fn no_timeout_yet(l: rl::Log, start: int)
  requires
    plain_log(l),
    forall |i: int| 0 <= i < l.len() ==> #[trigger] l[i] != clock_shows(2),
    0 <= start,
  ensures
    wake_on_expired::find_first_timeout_point_from(l, 0, start) == -1,
  decreases l.len() - start,
{
  if start < l.len() {
    plain_flags(l, start);
    assert(l[start] != clock_shows(2));
    no_timeout_yet(l, start + 1);
  }
}

#[verifier::rlimit(60)]
proof fn plain_log_keeps_rules(l: rl::Log)
  requires
    plain_log(l),
    park_rules(l),
    ({
      ||| exists |w: int| 0 <= w < l.len() && #[trigger] l[w] == timer_wake()
      ||| forall |i: int| 0 <= i < l.len() ==> #[trigger] l[i] != clock_shows(2)
    }),
  ensures
    reactor_inv(l),
{
  assert forall |i: int| #![trigger rl::is_succ_register_timer_at(l, i)] #![trigger rl::is_wake_task_at(l, i)]
    #![trigger rl::io_syscall_registered_at(l, i)] #![trigger rl::io_syscall_register_at(l, i)]
    #![trigger rl::io_syscall_deregistered_at(l, i)] #![trigger rl::is_succ_set_waker_at(l, i)]
    #![trigger rl::is_io_event_ready_at(l, i)] #![trigger rl::is_inbound_register_io_end_at(l, i)]
    #![trigger rl::is_inbound_deregister_io_end_at(l, i)] #![trigger l[i]]
    ({
      &&& rl::is_succ_register_timer_at(l, i) <==> i == 0
      &&& !rl::io_syscall_registered_at(l, i) && !rl::io_syscall_register_at(l, i) && !rl::io_syscall_deregistered_at(l, i)
      &&& !rl::is_succ_set_waker_at(l, i) && !rl::is_io_event_ready_at(l, i)
      &&& !rl::is_inbound_register_io_end_at(l, i) && !rl::is_inbound_deregister_io_end_at(l, i)
      &&& rl::is_wake_task_at(l, i) ==> l[i] == timer_wake() && i > 0
    }) by { plain_flags(l, i); }
  let future = timer_deadline_future::timer_deadline_future();
  assert forall |i: int| #[trigger] (future.acceptance)(l, i) implies (future.validity)(l, i) by {
    assert(rl::is_succ_register_timer_at(l, i));
    assert(rl::max_timestamp_up_to(l, 0) == 0);
  }
  let unique = timer_reg_uniqueness::timer_reg_uniqueness();
  assert forall |i: int| #[trigger] (unique.acceptance)(l, i) implies (unique.validity)(l, i) by {
    assert(rl::is_succ_register_timer_at(l, i));
    timer_reg_uniqueness::intro_no_prior_timer_registration(l, 7, 0);
  }
  let disjoint = timer_io_disjoint::timer_io_disjoint_at_timer();
  assert forall |i: int| #[trigger] (disjoint.acceptance)(l, i) implies (disjoint.validity)(l, i) by {
    assert(rl::is_succ_register_timer_at(l, i));
    timer_io_disjoint::intro_no_io_syscall_registration_with_rid(l, 7, 0);
  }
  let waker = timer_waker_validity::timer_waker_validity();
  assert forall |i: int| #[trigger] (waker.acceptance)(l, i) implies (waker.validity)(l, i) by {
    assert(rl::is_wake_task_at(l, i));
    let j = choose |j: int| 0 <= j < i && rl::is_succ_register_timer_at(l, j)
      && re::get_register_timer_rid(l[j]) == re::get_wake_task_source_rid(l[i]) && rl::timer_active_at(l, j, i);
    assert(l[j] == l[0]);
  }
  let known = wake_has_registration::wake_has_registration();
  assert forall |i: int| #[trigger] (known.acceptance)(l, i) implies (known.validity)(l, i) by {
    assert(rl::is_wake_task_at(l, i));
    assert(rl::is_succ_register_timer_at(l, 0) && l[0] == timer_set());
  }
  let expired = wake_on_expired::wake_on_expired();
  assert forall |i: int| #[trigger] (expired.acceptance)(l, i) implies
    exists |j: int| #![trigger (expired.fulfillment)(l, i, j)]
      j > i && (expired.fulfillment)(l, i, j) && (expired.timely)(l, i, j) by {
    assert(rl::is_succ_register_timer_at(l, i));
    if exists |w: int| 0 <= w < l.len() && #[trigger] l[w] == timer_wake() {
      let w = choose |w: int| 0 <= w < l.len() && #[trigger] l[w] == timer_wake();
      assert(rl::is_wake_task_at(l, w));
    } else {
      no_timeout_yet(l, 1);
    }
  }
}

spec fn reactor_log_ok(n: nat) -> bool {
  let l = reactor_after(n);
  &&& n == 0 ==> l.len() == 0
  &&& n == 1 ==> l.len() == 5
  &&& n == 2 ==> l.len() == 9
  &&& n >= 1 ==> plain_log(l) && l.len() >= 5 && l[2] == clock_shows(1)
  &&& n >= 2 ==> l.len() >= 9 && l[6] == clock_shows(1)
  &&& n < 3 ==> forall |i: int| 0 <= i < l.len() ==> #[trigger] l[i] != clock_shows(2) && l[i] != timer_wake()
  &&& n >= 3 ==> l.len() >= 14 && l[10] == clock_shows(2) && l[12] == timer_wake()
  &&& park_rules(l)
  &&& reactor_inv(l)
}

#[verifier::rlimit(60)]
proof fn reactor_log_grows(n: nat)
  requires
    n >= 1,
    reactor_log_ok((n - 1) as nat),
  ensures
    reactor_log_ok(n),
    reactor_progress(reactor_after((n - 1) as nat), reactor_after(n)),
{
  let l = reactor_after((n - 1) as nat);
  let l2 = reactor_after(n);
  let r = nth_round(n);
  let m = l.len() as int;
  assert(l2 == l + r);
  assert forall |i: int| 0 <= i < m implies l[i] == #[trigger] l2[i] by { }
  assert forall |i: int| m <= i < l2.len() implies #[trigger] l2[i] == r[i - m] by { }
  assert(rl::is_prefix_of(l, l2)) by { assert(l =~= l2.subrange(0, m)); }
  let start = if n == 1 { 1int } else { m };
  assert(l2[start] == round_begins());
  assert(l2[start + 1] == if n < 3 { clock_shows(1) } else { clock_shows(2) });
  assert(l2[start + 2] == no_events());
  assert(n == 3 ==> l2[start + 3] == timer_wake());
  assert(l2[l2.len() - 1] == r[r.len() - 1]);
  one_more_round(l, l2, start, l2.len() - 1);
  assert(plain_log(l2)) by {
    assert forall |i: int| 1 <= i < l2.len() implies is_plain(#[trigger] l2[i]) by {
      if i < m { assert(is_plain(l[i])); } else { assert(l2[i] == r[i - m]); }
    }
  }
  if n >= 3 { assert(l2[12] == timer_wake()); }
  plain_log_keeps_rules(l2);
}

proof fn reactor_log_rules(n: nat)
  ensures
    reactor_log_ok(n),
  decreases n,
{
  if n > 0 {
    reactor_log_rules((n - 1) as nat);
    reactor_log_grows(n);
  }
}

pub proof fn looks_counted(l: rl::Log, start: int)
  requires
    0 <= start <= l.len(),
  ensures
    count_get_current_time_in_range(l, start, l.len() as int) == if start < l.len() {
      count_get_current_time_in_range(l, start + 1, l.len() as int) + if rl::is_get_current_time_at(l, start) { 1nat } else { 0 }
    } else {
      0
    },
{
}

proof fn latest_time_grows(l: rl::Log, i: int, k: int)
  requires
    0 <= i < k <= l.len(),
    l[i] == clock_shows(2),
  ensures
    rl::max_timestamp_up_to(l, k) >= 2,
  decreases k,
{
  if i < k - 1 { latest_time_grows(l, i, k - 1); }
}

/// The third look at the clock is the one that shows the deadline.
proof fn deadline_comes(n: nat, rounds: nat)
  requires
    n >= 1,
    rounds >= 3,
  ensures
    crate::reactor::proof::timer_liveness::deadline_comes_within(reactor_after(n), 0, rounds),
{
  let l = reactor_after(n);
  reactor_log_rules(n);
  if n >= 3 {
    latest_time_grows(l, 10, l.len() as int);
  } else {
    reveal_with_fuel(reactor_after, 3);
    looks_counted(l, 0);
    looks_counted(l, 1);
    looks_counted(l, 2);
    looks_counted(l, 3);
    looks_counted(l, 4);
    looks_counted(l, 5);
    if n == 2 {
      looks_counted(l, 6);
      looks_counted(l, 7);
      looks_counted(l, 8);
      looks_counted(l, 9);
    }
  }
}

// === The task's log ===

proof fn task_events(l: ul::Log)
  requires
    l == first_poll() || l == both_polls(),
  ensures
    l.len() == 3 || l.len() == 5,
    l[1] == first_poll()[1],
    forall |i: int| 0 <= i < l.len() ==> (is_reactor_operation(#[trigger] l[i]) <==> i == 1),
    forall |i: int| 0 <= i < l.len() ==> !ue::is_register_io(#[trigger] l[i]) && !ue::is_deregister_timer(l[i])
      && !ue::is_deregister_io(l[i]) && !ue::is_set_waker(l[i]) && !ue::is_defer(l[i]) && !ue::is_pass_waker(l[i]),
    forall |i: int| 0 <= i < l.len() ==> (ue::is_poll_end_pending(#[trigger] l[i]) <==> i == 2),
{
  let whole = both_polls();
  assert(whole[0] == first_poll()[0] && whole[1] == first_poll()[1] && whole[2] == first_poll()[2]);
}

proof fn task_log_rules(l: ul::Log)
  requires
    l == first_poll() || l == both_polls(),
  ensures
    utilities_inv(l),
    !waits_only_for_task_wake(l),
{
  task_events(l);
  let wake = wakeup_guarantee();
  assert forall |i: int| #[trigger] (wake.acceptance)(l, i) implies (wake.validity)(l, i) by {
    assert(i == 2);
    assert(l[0] == first_poll()[0] && l[2] == first_poll()[2]);
    reveal_with_fuel(ul::find_last_poll_begin, 4);
    assert(ul::in_current_poll_cycle(l, 1, 2));
    assert(ul::has_timer_registered_in_current_poll(l, 7, 2));
  }
  let last = l.len() - 1;
  if ul::has_pass_waker_in_current_poll(l, last) {
    let j = choose |j: int| #![trigger l[j]] ul::in_current_poll_cycle(l, j, last) && ue::is_pass_waker(l[j]);
    assert(0 <= j < l.len());
  }
}

// === Each state of the run ===

proof fn queue_facts(tid: TaskId, n: nat)
  ensures
    joined_ids(queue_after(tid, n)) == if n < 3 { seq![tid] } else { seq![tid, tid] },
    waiting(logs_after(tid, n)) == if n == 0 { seq![tid] } else { seq![] },
    forall |i: int| !#[trigger] on_its_way_since(queue_after(tid, n), i, tid),
{
  let q = queue_after(tid, n);
  worker_log_counts(tid, n);
  let first = seq![joined(tid, How::Spawned)];
  assert(first.drop_last() =~= seq![]);
  assert(joined_ids(first) =~= seq![tid]) by { reveal_with_fuel(joined_ids, 2); }
  if n >= 3 {
    let two = seq![joined(tid, How::Spawned), QueueEvent::Waking(tid)];
    assert(two.drop_last() =~= first);
    assert(q.drop_last() =~= two);
    assert(joined_ids(two) == joined_ids(first));
    assert(joined_ids(q) =~= seq![tid, tid]);
  }
  assert(waiting(logs_after(tid, n)) =~= if n == 0 { seq![tid] } else { seq![] });
  assert forall |i: int| !#[trigger] on_its_way_since(q, i, tid) by {
    if on_its_way_since(q, i, tid) {
      assert(i == 1);
      assert(joins_woken_at(q, 2, tid));
    }
  }
}

proof fn only_one_owned(tid: TaskId, limits: Limits, n: nat)
  ensures
    forall |t: TaskId| #[trigger] owns(state_after(tid, limits, n), 1, t) <==> t == tid,
    wakes_go_to_owner(state_after(tid, limits, n), 1),
{
  let s = state_after(tid, limits, n);
  assert(s.workers[1] == logs_after(tid, n));
  assert(s.workers[1].queue[0] == joined(tid, How::Spawned));
}

#[verifier::rlimit(60)]
proof fn logs_fit(tid: TaskId, limits: Limits, n: nat)
  requires
    n >= 1,
  ensures
    action_mediation_state(state_after(tid, limits, n).view_with_others(1)),
    observation_consistency_state(state_after(tid, limits, n).view(1)),
{
  let st = state_after(tid, limits, n);
  let s = st.view_with_others(1);
  assert(st.workers[1] == logs_after(tid, n));
  assert(s.task_logs =~= tasks_after(tid, n));
  let t = s.task_logs[tid];
  let r = s.reactor_log;
  task_events(t);
  reactor_log_rules(n);
  worker_log_rules(tid, n, 1);
  assert forall |i: int| 0 <= i < r.len() implies
    (is_task_initiated_reactor_event(#[trigger] r[i]) <==> i == 0) && !re::is_succ_deregister_timer(r[i])
      && !re::is_io_syscall_deregister(r[i]) by { plain_flags(r, i); }
  assert(succ_reactor_event_matches_task_operation(r[0], t[1]));
  assert(re::is_succ_register_timer(r[0]));
  assert forall |j: int| #![trigger r[j]] 0 <= j < r.len()
    && (re::is_succ_register_timer(r[j]) || re::is_succ_io_syscall_register(r[j])) implies j == 0 by {
    assert(is_task_initiated_reactor_event(r[j]));
  }
  monotonic_alignment_holds_no_two_ops(s);
  reveal(succ_deregister_by_owner);
  reveal(succ_deregister_io_by_owner);
  reveal(deregister_matches_own_registration);
  reveal(deregister_io_matches_own_registration);
  polls_fit(tid, limits, n);
}

proof fn last_poll_facts(tid: TaskId, n: nat)
  ensures
    n == 0 ==> !has_poll_for_id(worker_log(tid, n), tid),
    1 <= n < 3 ==> last_poll_is_pending(worker_log(tid, n), tid),
    n >= 3 ==> !last_poll_is_pending(worker_log(tid, n), tid) && task_polled_to_ready(worker_log(tid, n), tid),
    forall |t: TaskId| t != tid ==> !#[trigger] has_poll_for_id(worker_log(tid, n), t),
{
  let l = worker_log(tid, n);
  worker_log_rules(tid, n, 1);
  assert forall |t: TaskId| t != tid implies !#[trigger] has_poll_for_id(l, t) by {
    if has_poll_for_id(l, t) {
      let i = choose |i: int| #![trigger l[i]] 0 <= i < l.len() && is_poll_task_for_id_at(l, i, t);
      assert(is_poll_task_at(l, i));
    }
  }
  if n >= 1 {
    let p = if n < 3 { 2int } else { 17 };
    assert(is_poll_task_for_id_at(l, p, tid) && l[p] == l[p]);
    assert(has_poll_for_id(l, tid));
    last_poll_idx_properties(l, tid);
    let last = last_poll_idx_for_id(l, tid);
    assert(is_poll_task_at(l, last));
    assert(last == p) by { if last < p { assert(!is_poll_task_for_id_at(l, p, tid)); } }
    if n >= 3 { assert(is_poll_ready_for_id_at(l, p, tid) && l[p] == l[p]); }
  }
}

proof fn polls_fit(tid: TaskId, limits: Limits, n: nat)
  requires
    n >= 1,
  ensures
    observation_consistency_state(state_after(tid, limits, n).view(1)),
{
  hide(worker_log);
  let st = state_after(tid, limits, n);
  let s = st.view(1);
  assert(st.workers[1] == logs_after(tid, n));
  last_poll_facts(tid, n);
  assert(pending_poll_inv(s)) by {
    assert forall |t: TaskId| #![trigger s.task_logs[t]] s.task_logs.contains_key(t)
      && last_poll_is_pending(s.executor_log, t) implies task_log_ends_with_pending(s.task_logs[t]) by {
      assert(t == tid && n < 3);
      task_events(first_poll());
    }
  }
  assert(polled_task_has_log_inv(s)) by {
    assert(s.task_logs.contains_key(tid));
    assert forall |t: TaskId| #[trigger] has_poll_for_id(s.executor_log, t) implies s.task_logs.contains_key(t) by {
      assert(t == tid);
    }
  }
}

#[verifier::rlimit(60)]
proof fn state_is_ok(tid: TaskId, limits: Limits, n: nat)
  requires
    n >= 1,
    enough_for_the_run(limits),
  ensures
    runtime_ok(state_after(tid, limits, n), 1),
    environment_ok(state_after(tid, limits, n), 1, tid),
{
  let s = state_after(tid, limits, n);
  let v = s.view(1);
  let l = s.workers[1];
  assert(l == logs_after(tid, n));
  let t = l.tasks[tid];
  only_one_owned(tid, limits, n);
  queue_facts(tid, n);
  worker_log_counts(tid, n);
  worker_log_rules(tid, n, limits.per_tick);
  reactor_log_rules(n);
  logs_fit(tid, limits, n);
  task_log_rules(t);
  task_events(t);
  last_poll_facts(tid, n);
  assert(timers_behave(v, tid)) by {
    assert forall |reg: int| #[trigger] is_timer_of(v, tid, reg) implies ({
      &&& wake_on_expired::timer_not_deregistered_through(v.reactor_log, reg, v.reactor_log.len() as int)
      &&& crate::reactor::proof::timer_liveness::deadline_comes_within(v.reactor_log, reg, limits.max_timer_rounds)
    }) by {
      plain_flags(v.reactor_log, reg);
      deadline_comes(n, limits.max_timer_rounds);
      assert forall |j: int| reg < j < v.reactor_log.len() implies !#[trigger] rl::is_succ_deregister_timer_at(v.reactor_log, j) by {
        plain_flags(v.reactor_log, j);
      }
    }
  }
  assert(sockets_behave(v, tid)) by {
    assert forall |rid: crate::reactor::spec::types::ResourceIdView| !#[trigger] is_awaited_by(v, tid, rid) by { }
  }
}

// === Each step ===

proof fn reactor_did_not_wake(tid: TaskId, limits: Limits, n: nat)
  requires
    n != 0,
    n < 3,
  ensures
    !waker_was_called(state_after(tid, limits, n).view(1), tid),
{
  let s = state_after(tid, limits, n);
  let v = s.view(1);
  assert(s.workers[1] == logs_after(tid, n));
  task_events(first_poll());
  reactor_log_rules(n);
  reveal(reactor_wake_arrival);
  assert forall |i: int| !rl::is_wake_task_at(v.reactor_log, i) by { plain_flags(v.reactor_log, i); }
  let last = v.task_logs[tid].len() - 1;
  if ul::has_defer_in_current_poll(v.task_logs[tid], last) {
    let j = choose |j: int| #![trigger v.task_logs[tid][j]]
      ul::in_current_poll_cycle(v.task_logs[tid], j, last) && ue::is_defer(v.task_logs[tid][j]);
    assert(0 <= j <= last);
  }
}

#[verifier::rlimit(100)]
proof fn logs_grow_together(tid: TaskId, limits: Limits, n: nat)
  requires
    n >= 1,
  ensures
    action_mediation_step(
      state_after(tid, limits, (n - 1) as nat).view_with_others(1), state_after(tid, limits, n).view_with_others(1)),
    observation_consistency_step(state_after(tid, limits, (n - 1) as nat).view(1), state_after(tid, limits, n).view(1)),
{
  let before = (n - 1) as nat;
  let (a, b) = (state_after(tid, limits, before), state_after(tid, limits, n));
  let (s, s2) = (a.view_with_others(1), b.view_with_others(1));
  assert(a.workers[1] == logs_after(tid, before) && b.workers[1] == logs_after(tid, n));
  assert(s.task_logs =~= tasks_after(tid, before));
  assert(s2.task_logs =~= tasks_after(tid, n));
  let t = s2.task_logs[tid];
  let r = s2.reactor_log;
  task_events(t);
  reactor_log_rules(before);
  reactor_log_rules(n);
  worker_log_rules(tid, before, 1);
  worker_log_rules(tid, n, 1);
  last_poll_facts(tid, n);
  assert forall |i: int| 0 <= i < r.len() implies (is_task_initiated_reactor_event(#[trigger] r[i]) <==> i == 0) by {
    plain_flags(r, i);
  }
  assert(succ_reactor_event_matches_task_operation(r[0], t[1]));
  if n == 1 { assert(is_new_task_operation(s, s2, tid, 1)); }
  // Only the first and the third tick have a poll.
  let (l, l2) = (s.executor_log, s2.executor_log);
  assert forall |i: int, u: TaskId| #![trigger l2[i], s2.task_logs[u]]
    l.len() <= i < l2.len() && is_poll_task_for_id_at(l2, i, u) implies u == tid && (n == 1 && i == 2 || n == 3 && i == 17) by {
    assert(is_poll_task_at(l2, i));
  }
  if n == 1 { assert(is_poll_task_for_id_at(l2, 2, tid) && l2[2] == l2[2]); }
  if n == 3 { assert(is_poll_task_for_id_at(l2, 17, tid) && l2[17] == l2[17]); }
}

#[verifier::rlimit(60)]
proof fn one_step(tid: TaskId, limits: Limits, n: nat)
  requires
    n >= 1,
    enough_for_the_run(limits),
  ensures
    one_tick_of(state_after(tid, limits, (n - 1) as nat), state_after(tid, limits, n), 1),
{
  let before = (n - 1) as nat;
  let (s, s2) = (state_after(tid, limits, before), state_after(tid, limits, n));
  let (l, l2) = (s.workers[1], s2.workers[1]);
  assert(l == logs_after(tid, before) && l2 == logs_after(tid, n));
  state_is_ok(tid, limits, n);
  worker_log_rules(tid, before, limits.per_tick);
  worker_log_grows(tid, n, limits.per_tick);
  worker_log_counts(tid, n);
  reactor_log_rules(before);
  reactor_log_grows(n);
  logs_grow_together(tid, limits, n);
  assert(l.queue.is_prefix_of(l2.queue)) by { assert(l.queue =~= l2.queue.subrange(0, l.queue.len() as int)); }
  assert(task_logs_grow(l.tasks, l2.tasks));
  assert(logs_grow(s, s2)) by {
    assert forall |v: Wid| 0 <= v < s.workers.len() implies worker_logs_grow(s.workers[v], #[trigger] s2.workers[v]) by {
      if v == 0 { assert(s.workers[0] == s2.workers[0]); }
    }
  }
  assert(called_wakers_wake(s, s2, 1)) by {
    only_one_owned(tid, limits, before);
    last_poll_facts(tid, before);
    if 1 <= before < 3 { reactor_did_not_wake(tid, limits, before); }
  }
}

// === The run ===

pub proof fn a_run_of_any_length(tid: TaskId, limits: Limits, n: nat)
  requires
    enough_for_the_run(limits),
  ensures
    runs(two_workers(tid, limits), state_after(tid, limits, n), 1, tid, n),
  decreases n,
{
  let start = two_workers(tid, limits);
  let step = |a: RuntimeState, b: RuntimeState| one_tick_of(a, b, 1);
  let env = |a: RuntimeState, t: TaskId| environment_ok(a, 1, t);
  if n == 0 {
    assert(logs_after(tid, 0) == start.workers[1]);
    assert(state_after(tid, limits, 0).workers =~= start.workers);
    theorem_has_a_start(tid, limits);
    env_progress_n_zero(step, start, env, tid);
  } else {
    let before = (n - 1) as nat;
    a_run_of_any_length(tid, limits, before);
    one_step(tid, limits, n);
    state_is_ok(tid, limits, n);
    env_progress_n_step(step, start, state_after(tid, limits, before), state_after(tid, limits, n), before, env, tid);
  }
}

/// All that the theorem assumes holds in this run, from its start and for as many ticks as the theorem asks for. The task is
/// finished at its end, and two looks at the clock showed the same millisecond while the task waited for its timer.
pub proof fn the_assumptions_can_hold(tid: TaskId, limits: Limits)
  requires
    enough_for_the_run(limits),
  ensures
    ({
      let start = two_workers(tid, limits);
      let end = state_after(tid, limits, ticks_to_finish(limits, 0));
      let looks = end.workers[1].reactor;
      &&& theorem_applies(start, 1, tid, 0)
      &&& runs(start, end, 1, tid, ticks_to_finish(limits, 0))
      &&& task_polled_to_ready(end.workers[1].worker, tid)
      &&& looks[0] == timer_set() && looks[2] == clock_shows(1) && looks[6] == clock_shows(1) && looks[12] == timer_wake()
    }),
{
  let n = ticks_to_finish(limits, 0);
  theorem_has_a_start(tid, limits);
  a_run_of_any_length(tid, limits, n);
  assert(n >= 3) by {
    assert(limits.max_polls * ticks_between_polls(limits) >= 2 * 4) by (nonlinear_arith)
      requires limits.max_polls >= 2, ticks_between_polls(limits) >= 4;
  }
  last_poll_facts(tid, n);
  reactor_log_rules(n);
  assert(state_after(tid, limits, n).workers[1] == logs_after(tid, n));
}

}
