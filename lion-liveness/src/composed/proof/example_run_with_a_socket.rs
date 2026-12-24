use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use crate::composed::proof::example::*;
#[cfg(verus_keep_ghost)]
use crate::composed::proof::example_run::*;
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
use crate::executor::invariants::{executor_inv, fifo_task_selection::*, valid_task_polling::*};
#[cfg(verus_keep_ghost)]
use crate::executor::proof::local_wait::last_poll_idx_properties;
use crate::executor::spec::events::*;
use crate::executor::spec::log::{Log as ExecutorLog, *};
use crate::executor::spec::types::PollResult;
#[cfg(verus_keep_ghost)]
use crate::framework::{action_safety::*, local_liveness::*, module_spec::*};
#[cfg(verus_keep_ghost)]
use crate::reactor::{
  contracts::bounded_io_wakeup::*, invariants::*, may_be_outside_a_park, reactor_progress,
};
use crate::reactor::spec::{events as re, log as rl, types::*};
#[cfg(verus_keep_ghost)]
use crate::utilities::invariants::{resource_ownership::*, wakeup_guarantee::*};
use crate::utilities::spec::{events as ue, log as ul};

// A second run that keeps to everything that the theorem assumes. Here the task waits for a socket with a timeout, and
// then for another worker.
//
// It starts from `two_workers`, too. The ticks of worker 1:
//   1. It takes the new task and polls it. The task registers a socket, and waits until it can read, but not
//      longer than until millisecond 9. Nothing arrives yet.
//   2. The socket is ready, and the reactor wakes the task. The rest of the tick polls it. It drops the timeout, long
//      before its time, and the socket. Then it waits for a thread outside of worker 1, and nothing else can wake it.
//   3. Nothing to do.
//   4. Another thread wins the wake of the task: `Waking`. Worker 1 sees that, but the task is not in the queue yet.
//   5. The other thread is held up. At last it puts the task into the queue, right after worker 1 looked there.
//   6. The worker finds the task and polls it, and it is finished.
//   7 and later: nothing to do.
//
// The other thread may be worker 0, which hangs in the middle of a tick all along. The logs do not say who it is.
//
// DEPENDS ON THE OWNER RULE (`wakes_go_to_owner`): `Waking` in tick 4 and `Joined` in tick 5 are in the log of worker 1's
// queue, though another thread wakes the task. If the worker that wakes a task could keep it, both would be in that
// worker's log, and it would poll the task. The ticks before do not depend on the rule.

verus! {

// === The logs after n ticks ===

/// What worker 1 logs in its n-th tick. The first one is tick 1.
pub open spec fn tick_of(tid: TaskId, n: nat) -> ExecutorLog {
  if n == 1 {
    seq![
      tick_begins(), ExecutorEvent::Queue(joined(tid, How::Spawned)), polled(tid, PollResult::Pending), nothing_there(),
      sleeps(), nothing_there(), tick_ends(),
    ]
  } else if n == 2 {
    seq![
      tick_begins(), nothing_there(), sleeps(), ExecutorEvent::Queue(QueueEvent::Waking(tid)),
      ExecutorEvent::Queue(joined(tid, How::Woken)), polled(tid, PollResult::Pending), nothing_there(), tick_ends(),
    ]
  } else if n == 4 {
    seq![
      tick_begins(), ExecutorEvent::Queue(QueueEvent::Waking(tid)), nothing_there(), sleeps(), nothing_there(),
      tick_ends(),
    ]
  } else if n == 6 {
    seq![
      tick_begins(), ExecutorEvent::Queue(joined(tid, How::Woken)), polled(tid, PollResult::Ready(())), nothing_there(),
      sleeps(), nothing_there(), tick_ends(),
    ]
  } else {
    seq![tick_begins(), nothing_there(), sleeps(), nothing_there(), tick_ends()]
  }
}

pub open spec fn worker_after(tid: TaskId, n: nat) -> ExecutorLog
  decreases n,
{
  if n == 0 { seq![] } else { worker_after(tid, (n - 1) as nat) + tick_of(tid, n) }
}

/// The log of the queue after so many of its events.
pub open spec fn queue_events(tid: TaskId, k: int) -> Seq<QueueEvent> {
  seq![
    joined(tid, How::Spawned), QueueEvent::Waking(tid), joined(tid, How::Woken), QueueEvent::Waking(tid),
    joined(tid, How::Woken),
  ].take(k)
}

/// After tick 5 the queue is one event ahead of what worker 1 has seen.
pub open spec fn queue_len_after(n: nat) -> int {
  if n < 2 { 1 } else if n < 4 { 3 } else if n < 5 { 4 } else { 5 }
}

pub open spec fn seen_after(n: nat) -> int {
  if n < 1 { 0 } else if n < 2 { 1 } else if n < 4 { 3 } else if n < 6 { 4 } else { 5 }
}

/// All that the reactor logs in the first two ticks. The socket has number 5, the timeout number 7.
pub open spec fn two_rounds() -> rl::Log {
  let can_read = (true, false);
  seq![
    // The first poll.
    re::ReactorEvent::Inbound(re::InboundCall::RegisterIoResource { source: 1, interest: can_read, result: None }),
    re::ReactorEvent::Outbound(re::OutboundCall::RegisterIoResource {
      source: 1, resource_id: 5, interest: can_read, result: IoResultView::Ok(()) }),
    re::ReactorEvent::Inbound(re::InboundCall::RegisterIoResource {
      source: 1, interest: can_read, result: Some(IoResultView::Ok(5)) }),
    re::ReactorEvent::Inbound(re::InboundCall::SetWaker { resource_id: 5, interest: can_read, waker: 3, result: None }),
    re::ReactorEvent::Inbound(re::InboundCall::SetWaker {
      resource_id: 5, interest: can_read, waker: 3, result: Some(IoResultView::Ok(())) }),
    re::ReactorEvent::Inbound(re::InboundCall::RegisterTimer {
      deadline: 9, waker: 3, result: Some(IoResultView::Ok(7)) }),
    // The first round.
    round_begins(), clock_shows(1), no_events(), round_ends(),
    // The second round.
    round_begins(), clock_shows(1),
    re::ReactorEvent::Outbound(re::OutboundCall::PollEvents { timeout: None, result: IoResultView::Ok(1) }),
    re::ReactorEvent::Outbound(re::OutboundCall::IoEventReady {
      event: IoEventView { resource_id: 5, readable: true, writable: false } }),
    re::ReactorEvent::Outbound(re::OutboundCall::WakeTask { waker: 3, source_rid: 5 }),
    round_ends(),
    // The second poll.
    re::ReactorEvent::Inbound(re::InboundCall::DeregisterTimer { resource_id: 7, result: true }),
    re::ReactorEvent::Inbound(re::InboundCall::DeregisterIoResource { resource_id: 5, result: None }),
    re::ReactorEvent::Outbound(re::OutboundCall::DeregisterIoResource {
      source: 1, resource_id: 5, result: IoResultView::Ok(()) }),
    re::ReactorEvent::Inbound(re::InboundCall::DeregisterIoResource {
      resource_id: 5, result: Some(IoResultView::Ok(())) }),
  ]
}

pub open spec fn quiet_round() -> rl::Log {
  seq![round_begins(), clock_shows(1), no_events(), round_ends()]
}

pub open spec fn rounds_after(n: nat) -> rl::Log
  decreases n,
{
  if n == 0 {
    seq![]
  } else if n == 1 {
    two_rounds().take(10)
  } else if n == 2 {
    two_rounds()
  } else {
    rounds_after((n - 1) as nat) + quiet_round()
  }
}

/// What the task does in its three polls.
pub open spec fn three_polls() -> ul::Log {
  seq![
    ue::UtilityEvent::Inbound(ue::InboundCall::Poll { result: None }),
    ue::UtilityEvent::Outbound(ue::OutboundCall::RegisterIo { resource_id: 5, interest: ue::Interest::Readable }),
    ue::UtilityEvent::Outbound(ue::OutboundCall::SetWaker {
      resource_id: 5, interest: ue::Interest::Readable, result: Some(()) }),
    ue::UtilityEvent::Outbound(ue::OutboundCall::RegisterTimer { resource_id: 7, deadline: 9 }),
    ue::UtilityEvent::Inbound(ue::InboundCall::Poll { result: Some(ue::PollResult::Pending) }),
    ue::UtilityEvent::Inbound(ue::InboundCall::Poll { result: None }),
    ue::UtilityEvent::Outbound(ue::OutboundCall::DeregisterTimer { resource_id: 7, result: true }),
    ue::UtilityEvent::Outbound(ue::OutboundCall::DeregisterIo { resource_id: 5 }),
    ue::UtilityEvent::Outbound(ue::OutboundCall::PassWaker { uid: 3 }),
    ue::UtilityEvent::Inbound(ue::InboundCall::Poll { result: Some(ue::PollResult::Pending) }),
    ue::UtilityEvent::Inbound(ue::InboundCall::Poll { result: None }),
    ue::UtilityEvent::Inbound(ue::InboundCall::Poll { result: Some(ue::PollResult::Ready) }),
  ]
}

pub open spec fn task_len_after(n: nat) -> int {
  if n < 2 { 5 } else if n < 6 { 10 } else { 12 }
}

pub open spec fn task_after(n: nat) -> ul::Log { three_polls().take(task_len_after(n)) }

pub open spec fn worker_logs_after(tid: TaskId, n: nat) -> WorkerLogs {
  WorkerLogs {
    queue: queue_events(tid, queue_len_after(n)),
    worker: worker_after(tid, n),
    reactor: rounds_after(n),
    tasks: if n == 0 { Map::empty() } else { Map::empty().insert(tid, task_after(n)) },
    others: Map::empty(),
  }
}

pub open spec fn after(tid: TaskId, limits: Limits, n: nat) -> RuntimeState {
  RuntimeState { workers: two_workers(tid, limits).workers.update(1, worker_logs_after(tid, n)), limits }
}

/// The limits for which we prove that this run fits. `max_wake_ticks` could be 4: the task is in the queue again at
/// the fourth end of a tick after its second poll. With 5 the proof is shorter.
pub open spec fn enough_for_this_run(limits: Limits) -> bool {
  &&& limits.per_tick >= 2 && limits.max_local_q >= 1 && limits.max_polls >= 3
  &&& limits.max_timer_rounds >= 2 && limits.max_io_rounds >= 2 && limits.max_wake_ticks >= 5
}

// === The worker's log ===

spec fn where_the_polls_are(tid: TaskId, n: nat) -> bool {
  let l = worker_after(tid, n);
  &&& n == 0 ==> l.len() == 0
  &&& n == 1 ==> l.len() == 7
  &&& n == 2 ==> l.len() == 15
  &&& n == 3 ==> l.len() == 20
  &&& n == 4 ==> l.len() == 26
  &&& n == 5 ==> l.len() == 31
  &&& n >= 6 ==> l.len() >= 38 && l[33] == polled(tid, PollResult::Ready(()))
  &&& n >= 1 ==> l.len() >= 7 && l[1] == ExecutorEvent::Queue(joined(tid, How::Spawned))
        && l[2] == polled(tid, PollResult::Pending)
  &&& n >= 2 ==> l.len() >= 15 && l[12] == polled(tid, PollResult::Pending)
  &&& forall |i: int| #[trigger] is_poll_task_at(l, i) ==> n >= 1 && i == 2 || n >= 2 && i == 12 || n >= 6 && i == 33
  &&& fifo_queue_at(l, l.len() as int).len() == 0
}

#[verifier::rlimit(100)]
proof fn worker_grows(tid: TaskId, n: nat, per_tick: nat)
  requires
    n >= 1,
    where_the_polls_are(tid, (n - 1) as nat),
    executor_inv(worker_after(tid, (n - 1) as nat), per_tick),
  ensures
    where_the_polls_are(tid, n),
    executor_progress(worker_after(tid, (n - 1) as nat), worker_after(tid, n), per_tick),
{
  let l = worker_after(tid, (n - 1) as nat);
  let l2 = worker_after(tid, n);
  let t = tick_of(tid, n);
  let m = l.len() as int;
  assert(l2 == l + t);
  assert forall |i: int| 0 <= i < m implies l[i] == #[trigger] l2[i] by { }
  assert forall |i: int| m <= i < l2.len() implies #[trigger] l2[i] == t[i - m] by { }
  assert(is_prefix_of(l, l2)) by { assert(l =~= l2.subrange(0, m)); }
  fifo_queue_prefix_preserved(l, l2, m);
  assert(fifo_queue_at(l2, m) =~= seq![]);
  assert(l2[m] == t[0] && l2[m + 1] == t[1] && l2[m + 2] == t[2] && l2[m + 3] == t[3] && l2[m + 4] == t[4]);
  assert forall |i: int| #[trigger] is_poll_task_at(l2, i) implies
    n >= 1 && i == 2 || n >= 2 && i == 12 || n >= 6 && i == 33 by {
    if i < m { assert(is_poll_task_at(l, i)); } else { assert(l2[i] == t[i - m]); }
  }
  assert(is_complete_tick_cycle(l2, m, l2.len() as int)) by {
    assert(l2[l2.len() - 1] == t[t.len() - 1]);
    assert forall |k: int| m < k < l2.len() - 1 implies
      !#[trigger] is_tick_begin_at(l2, k) && !is_tick_end_at(l2, k) by { assert(l2[k] == t[k - m]); }
  }
  assert(fifo_queue_at(l2, m + 1) =~= seq![]);
  if n == 1 || n == 6 {
    assert(l2[m + 5] == t[5] && l2[m + 6] == t[6]);
    assert(fifo_queue_at(l2, m + 2) =~= seq![tid]);
    assert(fifo_queue_at(l2, m + 3) =~= seq![]);
    assert(fifo_queue_at(l2, m + 4) =~= seq![]);
    assert(fifo_queue_at(l2, m + 5) =~= seq![]);
    assert(fifo_queue_at(l2, m + 6) =~= seq![]);
    assert(fifo_queue_at(l2, m + 7) =~= seq![]);
    a_poll_is_right(tid, l2, m + 2);
    one_more_tick(l, l2, per_tick, m + 4, m + 3);
  } else if n == 2 {
    assert(l2[m + 5] == t[5] && l2[m + 6] == t[6] && l2[m + 7] == t[7]);
    assert(fifo_queue_at(l2, m + 2) =~= seq![]);
    assert(fifo_queue_at(l2, m + 3) =~= seq![]);
    assert(fifo_queue_at(l2, m + 4) =~= seq![]);
    assert(fifo_queue_at(l2, m + 5) =~= seq![tid]);
    assert(fifo_queue_at(l2, m + 6) =~= seq![]);
    assert(fifo_queue_at(l2, m + 7) =~= seq![]);
    assert(fifo_queue_at(l2, m + 8) =~= seq![]);
    a_poll_is_right(tid, l2, m + 5);
    one_more_tick(l, l2, per_tick, m + 2, m + 1);
  } else if n == 4 {
    assert(l2[m + 5] == t[5]);
    assert(fifo_queue_at(l2, m + 2) =~= seq![]);
    assert(fifo_queue_at(l2, m + 3) =~= seq![]);
    assert(fifo_queue_at(l2, m + 4) =~= seq![]);
    assert(fifo_queue_at(l2, m + 5) =~= seq![]);
    assert(fifo_queue_at(l2, m + 6) =~= seq![]);
    one_more_tick(l, l2, per_tick, m + 3, m + 2);
  } else {
    assert(fifo_queue_at(l2, m + 2) =~= seq![]);
    assert(fifo_queue_at(l2, m + 3) =~= seq![]);
    assert(fifo_queue_at(l2, m + 4) =~= seq![]);
    assert(fifo_queue_at(l2, m + 5) =~= seq![]);
    one_more_tick(l, l2, per_tick, m + 2, m + 1);
  }
}

/// The poll at p takes tid, which is alone in the queue and was only pending before.
proof fn a_poll_is_right(tid: TaskId, l: ExecutorLog, p: int)
  requires
    2 <= p < l.len(),
    l[1] == ExecutorEvent::Queue(joined(tid, How::Spawned)),
    is_poll_task_for_id_at(l, p, tid) && get_poll_consumed(l[p]) == 1 && !(get_poll_result(l[p]) is Invalid),
    get_poll_task(l[p]) == Some(crate::executor::spec::types::TaskView { id: tid }),
    fifo_queue_at(l, p) == seq![tid],
    forall |i: int| 0 <= i < p && #[trigger] is_poll_task_at(l, i) ==> get_poll_result(l[i]) == PollResult::<()>::Pending,
  ensures
    (fifo_task_selection().validity)(l, p),
    (valid_task_polling().validity)(l, p),
{
  assert(poll_ok_at(l, p, tid, 1));
  assert(spawns(l[1], tid));
  assert(tid_was_spawned_before(l, p, tid));
  assert(!tid_returned_ready_before(l, p, tid)) by {
    assert forall |j: int| 0 <= j < p && is_poll_task_at(l, j) implies
      get_poll_result(#[trigger] l[j]) == PollResult::<()>::Pending by { }
  }
}

proof fn worker_rules(tid: TaskId, n: nat, per_tick: nat)
  ensures
    where_the_polls_are(tid, n),
    executor_inv(worker_after(tid, n), per_tick),
  decreases n,
{
  if n > 0 {
    worker_rules(tid, (n - 1) as nat, per_tick);
    worker_grows(tid, n, per_tick);
  }
}

spec fn polls_in(n: nat) -> nat { if n < 1 { 0 } else if n < 2 { 1 } else if n < 6 { 2 } else { 3 } }

#[verifier::rlimit(60)]
proof fn one_tick_counts(tid: TaskId, n: nat)
  requires
    n >= 1,
  ensures
    copied(tick_of(tid, n)) == if n == 1 {
      seq![joined(tid, How::Spawned)]
    } else if n == 2 {
      seq![QueueEvent::Waking(tid), joined(tid, How::Woken)]
    } else if n == 4 {
      seq![QueueEvent::Waking(tid)]
    } else if n == 6 {
      seq![joined(tid, How::Woken)]
    } else {
      seq![]
    },
    n_taken(tick_of(tid, n)) == if n == 1 || n == 2 || n == 6 { 1nat } else { 0 },
    count_polls_for_tid(tick_of(tid, n), tid) == if n == 1 || n == 2 || n == 6 { 1nat } else { 0 },
{
  let t = tick_of(tid, n);
  counts_step(t, tid, 0);
  counts_step(t, tid, 1);
  counts_step(t, tid, 2);
  counts_step(t, tid, 3);
  counts_step(t, tid, 4);
  if t.len() >= 6 { counts_step(t, tid, 5); }
  if t.len() >= 7 { counts_step(t, tid, 6); }
  if t.len() >= 8 { counts_step(t, tid, 7); }
  assert(t.take(0) =~= seq![]);
  assert(t.take(t.len() as int) =~= t);
  assert(copied(t) =~= if n == 1 {
    seq![joined(tid, How::Spawned)]
  } else if n == 2 {
    seq![QueueEvent::Waking(tid), joined(tid, How::Woken)]
  } else if n == 4 {
    seq![QueueEvent::Waking(tid)]
  } else if n == 6 {
    seq![joined(tid, How::Woken)]
  } else {
    seq![]
  });
}

proof fn worker_counts(tid: TaskId, n: nat)
  ensures
    copied(worker_after(tid, n)) == queue_events(tid, seen_after(n)),
    n_taken(worker_after(tid, n)) == polls_in(n),
    count_polls_for_tid(worker_after(tid, n), tid) == polls_in(n),
  decreases n,
{
  if n > 0 {
    let before = (n - 1) as nat;
    worker_counts(tid, before);
    one_tick_counts(tid, n);
    copied_of_both(worker_after(tid, before), tick_of(tid, n));
    polls_of_both(worker_after(tid, before), tick_of(tid, n), tid);
  }
  assert(copied(worker_after(tid, n)) =~= queue_events(tid, seen_after(n)));
}

/// A tick adds one end of a tick, so after n ticks no place in the log has more than n behind it.
proof fn one_more_end(l: ExecutorLog, l2: ExecutorLog, i: int)
  requires
    is_prefix_of(l, l2),
    is_complete_tick_cycle(l2, l.len() as int, l2.len() as int),
    0 <= i <= l2.len(),
  ensures
    i >= l.len() ==> count_tick_ends_after(l2, i) <= 1,
    i < l.len() ==> count_tick_ends_after(l2, i) == count_tick_ends_after(l, i) + 1,
    i == l.len() ==> count_tick_ends_after(l2, i) == 1,
  decreases l2.len() - i,
{
  if i < l2.len() {
    one_more_end(l, l2, i + 1);
    if i < l.len() {
      assert(l[i] == l2[i]);
    } else if i < l2.len() - 1 {
      assert(!is_tick_end_at(l2, i)) by {
        if i == l.len() { assert(is_tick_begin_at(l2, i)); } else { assert(!is_tick_begin_at(l2, i)); }
      }
    } else {
      assert(count_tick_ends_after(l2, i + 1) == 0);
    }
    assert(i == l.len() ==> l2.len() > i + 1);
    if l.len() <= i < l2.len() - 1 { ends_there(l, l2, i + 1); }
  }
}

proof fn ends_there(l: ExecutorLog, l2: ExecutorLog, i: int)
  requires
    is_complete_tick_cycle(l2, l.len() as int, l2.len() as int),
    l.len() < i < l2.len(),
  ensures
    count_tick_ends_after(l2, i) == 1,
  decreases l2.len() - i,
{
  if i < l2.len() - 1 {
    assert(!is_tick_begin_at(l2, i) && !is_tick_end_at(l2, i));
    ends_there(l, l2, i + 1);
  } else {
    assert(is_tick_end_at(l2, i));
    assert(count_tick_ends_between(l2, i + 1, l2.len() as int) == 0);
  }
}

proof fn few_ends(tid: TaskId, n: nat, i: int)
  requires
    0 <= i <= worker_after(tid, n).len(),
  ensures
    count_tick_ends_after(worker_after(tid, n), i) <= n,
  decreases n,
{
  if n > 0 {
    let before = (n - 1) as nat;
    let (l, l2) = (worker_after(tid, before), worker_after(tid, n));
    worker_rules(tid, before, 1);
    worker_grows(tid, n, 1);
    one_more_end(l, l2, i);
    if i < l.len() { few_ends(tid, before, i); }
  }
}

// === The reactor's log keeps to the rules of the reactor ===

/// The first k events are those of the first tick or of the first two. After that come only quiet rounds.
spec fn starts_with(l: rl::Log, k: int) -> bool {
  &&& k == 10 || k == 20
  &&& l.len() >= k
  &&& k == 10 ==> l.len() == 10
  &&& forall |i: int| 0 <= i < k ==> #[trigger] l[i] == two_rounds()[i]
  &&& forall |i: int| k <= i < l.len() ==> is_quiet(#[trigger] l[i])
}

spec fn is_quiet(e: re::ReactorEvent) -> bool {
  e == round_begins() || e == round_ends() || e == clock_shows(1) || e == no_events()
}

/// Which event is where.
#[verifier::rlimit(60)]
proof fn what_is_at(l: rl::Log, k: int, i: int)
  requires
    starts_with(l, k),
  ensures
    rl::io_syscall_register_at(l, i) <==> i == 1,
    rl::io_syscall_registered_at(l, i) <==> i == 1,
    rl::is_inbound_register_io_end_at(l, i) <==> i == 2,
    rl::is_succ_set_waker_at(l, i) <==> i == 4,
    rl::is_succ_register_timer_at(l, i) <==> i == 5,
    rl::is_io_event_ready_at(l, i) <==> k == 20 && i == 13,
    rl::is_wake_task_at(l, i) <==> k == 20 && i == 14,
    rl::is_deregister_timer_at(l, i) <==> k == 20 && i == 16,
    rl::is_succ_deregister_timer_at(l, i) <==> k == 20 && i == 16,
    rl::io_syscall_deregistered_at(l, i) <==> k == 20 && i == 18,
    rl::is_inbound_deregister_io_end_at(l, i) <==> k == 20 && i == 19,
    rl::is_get_current_time_at(l, i) ==> l[i] == clock_shows(1),
    0 <= i < l.len() ==> (is_task_initiated_reactor_event(l[i]) <==> i == 1 || i == 4 || i == 5 || i == 16 || i == 18),
{
  if 0 <= i < k {
    assert(l[i] == two_rounds()[i]);
  } else if k <= i < l.len() {
    assert(is_quiet(l[i]));
  }
}

proof fn timeout_never_comes(l: rl::Log, k: int, start: int)
  requires
    starts_with(l, k),
    0 <= start,
  ensures
    wake_on_expired::find_first_timeout_point_from(l, 5, start) == -1,
  decreases l.len() - start,
{
  if start < l.len() {
    what_is_at(l, k, start);
    assert(l[5] == two_rounds()[5]);
    timeout_never_comes(l, k, start + 1);
  }
}

#[verifier::rlimit(100)]
proof fn timer_rules(l: rl::Log, k: int)
  requires
    starts_with(l, k),
  ensures
    action_safety_satisfied(timer_deadline_future::timer_deadline_future(), l),
    action_safety_satisfied(timer_reg_uniqueness::timer_reg_uniqueness(), l),
    action_safety_satisfied(timer_io_disjoint::timer_io_disjoint_at_timer(), l),
    action_safety_satisfied(timer_io_disjoint::timer_io_disjoint_at_io(), l),
    action_safety_satisfied(timer_waker_validity::timer_waker_validity(), l),
    local_liveness_satisfied(wake_on_expired::wake_on_expired(), l),
{
  assert(l[1] == two_rounds()[1] && l[5] == two_rounds()[5]);
  let future = timer_deadline_future::timer_deadline_future();
  assert forall |i: int| #[trigger] (future.acceptance)(l, i) implies (future.validity)(l, i) by {
    what_is_at(l, k, i);
    what_is_at(l, k, 0);
    what_is_at(l, k, 2);
    what_is_at(l, k, 3);
    assert(l[0] == two_rounds()[0] && l[2] == two_rounds()[2] && l[3] == two_rounds()[3] && l[4] == two_rounds()[4]);
    reveal_with_fuel(rl::max_timestamp_up_to, 6);
    assert(rl::max_timestamp_up_to(l, 5) == 0);
  }
  let unique = timer_reg_uniqueness::timer_reg_uniqueness();
  assert forall |i: int| #[trigger] (unique.acceptance)(l, i) implies (unique.validity)(l, i) by {
    what_is_at(l, k, i);
    assert forall |j: int| 0 <= j < 5 implies !rl::is_succ_register_timer_at(l, j) by { what_is_at(l, k, j); }
    timer_reg_uniqueness::intro_no_prior_timer_registration(l, 7, 5);
  }
  let disjoint = timer_io_disjoint::timer_io_disjoint_at_timer();
  assert forall |i: int| #[trigger] (disjoint.acceptance)(l, i) implies (disjoint.validity)(l, i) by {
    what_is_at(l, k, i);
    assert forall |j: int| 0 <= j < 5 && rl::io_syscall_registered_at(l, j) implies
      re::get_io_syscall_register_rid(l[j]) == 5 by { what_is_at(l, k, j); }
    timer_io_disjoint::intro_no_io_syscall_registration_with_rid(l, 7, 5);
  }
  let disjoint_io = timer_io_disjoint::timer_io_disjoint_at_io();
  assert forall |i: int| #[trigger] (disjoint_io.acceptance)(l, i) implies (disjoint_io.validity)(l, i) by {
    what_is_at(l, k, i);
    assert forall |j: int| 0 <= j < 1 implies !rl::is_succ_register_timer_at(l, j) by { what_is_at(l, k, j); }
    timer_io_disjoint::intro_no_timer_with_rid_before(l, 5, 1);
  }
  let waker = timer_waker_validity::timer_waker_validity();
  assert forall |i: int| #[trigger] (waker.acceptance)(l, i) implies (waker.validity)(l, i) by {
    what_is_at(l, k, i);
    let j = choose |j: int| 0 <= j < i && rl::is_succ_register_timer_at(l, j)
      && re::get_register_timer_rid(l[j]) == re::get_wake_task_source_rid(l[i]) && rl::timer_active_at(l, j, i);
    what_is_at(l, k, j);
    assert(l[14] == two_rounds()[14]);
  }
  let expired = wake_on_expired::wake_on_expired();
  assert forall |i: int| #[trigger] (expired.acceptance)(l, i) implies
    exists |j: int| #![trigger (expired.fulfillment)(l, i, j)]
      j > i && (expired.fulfillment)(l, i, j) && (expired.timely)(l, i, j) by {
    what_is_at(l, k, i);
    timeout_never_comes(l, k, 6);
  }
}

#[verifier::rlimit(100)]
proof fn socket_rules(l: rl::Log, k: int)
  requires
    starts_with(l, k),
  ensures
    action_safety_satisfied(io_reg_uniqueness::io_reg_uniqueness(), l),
    action_safety_satisfied(register_io_in_cycle::register_io_in_cycle(), l),
    action_safety_satisfied(deregister_io_in_cycle::deregister_io_in_cycle(), l),
    action_safety_satisfied(inbound_register_io_result::inbound_register_io_result(), l),
    action_safety_satisfied(inbound_deregister_io_result::inbound_deregister_io_result(), l),
    action_safety_satisfied(set_waker_active_io::set_waker_active_io(), l),
{
  let r = two_rounds();
  assert(l[0] == r[0] && l[1] == r[1] && l[2] == r[2] && l[3] == r[3] && l[4] == r[4]);
  if k == 20 { assert(l[17] == r[17] && l[18] == r[18] && l[19] == r[19]); }
  let unique = io_reg_uniqueness::io_reg_uniqueness();
  assert forall |i: int| #[trigger] (unique.acceptance)(l, i) implies (unique.validity)(l, i) by {
    what_is_at(l, k, i);
    assert forall |j: int| 0 <= j < 1 implies !rl::io_syscall_registered_at(l, j) by { what_is_at(l, k, j); }
    io_reg_uniqueness::intro_no_prior_io_syscall_registration(l, 5, 1);
  }
  let reg = register_io_in_cycle::register_io_in_cycle();
  assert forall |i: int| #[trigger] (reg.acceptance)(l, i) implies (reg.validity)(l, i) by {
    what_is_at(l, k, i);
    assert(rl::is_inbound_register_io_begin_at(l, 0));
    assert(register_io_in_cycle::find_last_inbound_register_io_begin(l, 1) == 0);
  }
  let dereg = deregister_io_in_cycle::deregister_io_in_cycle();
  assert forall |i: int| #[trigger] (dereg.acceptance)(l, i) implies (dereg.validity)(l, i) by {
    what_is_at(l, k, i);
    assert(rl::is_inbound_deregister_io_begin_at(l, 17));
    assert(deregister_io_in_cycle::find_last_inbound_deregister_io_begin(l, 18) == 17);
  }
  let reg_result = inbound_register_io_result::inbound_register_io_result();
  assert forall |i: int| #[trigger] (reg_result.acceptance)(l, i) implies (reg_result.validity)(l, i) by {
    what_is_at(l, k, i);
    assert(rl::is_inbound_register_io_begin_at(l, 0));
    reveal_with_fuel(inbound_register_io_result::find_register_io_cycle_begin, 3);
    assert(inbound_register_io_result::find_register_io_cycle_begin(l, 2) == 0);
    assert(rl::io_syscall_register_at(l, 1) && l[1] == l[1]);
  }
  let dereg_result = inbound_deregister_io_result::inbound_deregister_io_result();
  assert forall |i: int| #[trigger] (dereg_result.acceptance)(l, i) implies (dereg_result.validity)(l, i) by {
    what_is_at(l, k, i);
    assert(rl::is_inbound_deregister_io_begin_at(l, 17));
    reveal_with_fuel(inbound_deregister_io_result::find_deregister_io_cycle_begin, 3);
    assert(inbound_deregister_io_result::find_deregister_io_cycle_begin(l, 19) == 17);
    assert(rl::io_syscall_deregistered_at(l, 18) && l[18] == l[18]);
  }
  let set = set_waker_active_io::set_waker_active_io();
  assert forall |i: int| #[trigger] (set.acceptance)(l, i) implies (set.validity)(l, i) by {
    what_is_at(l, k, i);
    active_when_the_waker_was_set(l, k);
  }
}

proof fn active_when_the_waker_was_set(l: rl::Log, k: int)
  requires
    starts_with(l, k),
  ensures
    rl::find_io_syscall_register_for_rid(l, 5, 4) == 1,
    rl::io_syscall_active_at_set_waker(l, 5, 4),
{
  assert(l[1] == two_rounds()[1]);
  what_is_at(l, k, 1);
  what_is_at(l, k, 2);
  what_is_at(l, k, 3);
  reveal_with_fuel(rl::find_io_syscall_register_for_rid, 4);
  assert forall |j: int| 1 < j < 4 implies !rl::io_syscall_deregistered_at(l, j) by { what_is_at(l, k, j); }
}

proof fn last_waker_is(l: rl::Log, k: int, before: int)
  requires
    starts_with(l, k),
    5 <= before <= l.len(),
  ensures
    find_last_set_waker_for_rid(l, 5, before) == 4,
    wake_on_io_ready::find_last_set_waker_for_rid_readable_rec(l, 5, before) == 4,
  decreases before,
{
  what_is_at(l, k, before - 1);
  assert(l[4] == two_rounds()[4]);
  if before > 5 { last_waker_is(l, k, before - 1); }
}

#[verifier::rlimit(100)]
proof fn wake_rules(l: rl::Log, k: int)
  requires
    starts_with(l, k),
  ensures
    action_safety_satisfied(io_ready_in_park::io_ready_in_park(), l),
    action_safety_satisfied(io_waker_validity::io_waker_validity(), l),
    action_safety_satisfied(wake_has_registration::wake_has_registration(), l),
    local_liveness_satisfied(wake_on_io_ready::wake_on_io_ready_readable(), l),
    local_liveness_satisfied(wake_on_io_ready::wake_on_io_ready_writable(), l),
{
  let r = two_rounds();
  assert(l[1] == r[1] && l[4] == r[4]);
  what_is_at(l, k, 1);
  what_is_at(l, k, 4);
  if k == 20 {
    assert(l[10] == r[10] && l[11] == r[11] && l[12] == r[12] && l[13] == r[13] && l[14] == r[14]);
    in_round_from(l, 10, 13);
    active_when_the_waker_was_set(l, k);
    last_waker_is(l, k, 13);
  }
  let ready = io_ready_in_park::io_ready_in_park();
  assert forall |i: int| #[trigger] (ready.acceptance)(l, i) implies (ready.validity)(l, i) by { what_is_at(l, k, i); }
  let waker = io_waker_validity::io_waker_validity();
  assert forall |i: int| #[trigger] (waker.acceptance)(l, i) implies (waker.validity)(l, i) by {
    what_is_at(l, k, i);
    assert(rl::is_succ_set_waker_at(l, 4) && l[4] == l[4]);
  }
  let known = wake_has_registration::wake_has_registration();
  assert forall |i: int| #[trigger] (known.acceptance)(l, i) implies (known.validity)(l, i) by {
    what_is_at(l, k, i);
    assert(rl::io_syscall_registered_at(l, 1) && l[1] == l[1]);
  }
  let read = wake_on_io_ready::wake_on_io_ready_readable();
  assert forall |i: int| #[trigger] (read.acceptance)(l, i) implies
    exists |j: int| #![trigger (read.fulfillment)(l, i, j)]
      j > i && (read.fulfillment)(l, i, j) && (read.timely)(l, i, j) by {
    what_is_at(l, k, i);
    what_is_at(l, k, 14);
    assert((read.fulfillment)(l, 13, 14));
  }
  let write = wake_on_io_ready::wake_on_io_ready_writable();
  assert forall |i: int| #[trigger] (write.acceptance)(l, i) implies
    exists |j: int| #![trigger (write.fulfillment)(l, i, j)]
      j > i && (write.fulfillment)(l, i, j) && (write.timely)(l, i, j) by { what_is_at(l, k, i); }
}

spec fn k_after(n: nat) -> int { if n < 2 { 10 } else { 20 } }

spec fn rounds_ok(n: nat) -> bool {
  let l = rounds_after(n);
  &&& n == 0 ==> l.len() == 0
  &&& n == 2 ==> l.len() == 20
  &&& n >= 1 ==> starts_with(l, k_after(n))
  &&& park_rules(l)
  &&& reactor_inv(l)
}

#[verifier::rlimit(60)]
proof fn rounds_grow(n: nat)
  requires
    n >= 1,
    rounds_ok((n - 1) as nat),
  ensures
    rounds_ok(n),
    reactor_progress(rounds_after((n - 1) as nat), rounds_after(n)),
{
  let l = rounds_after((n - 1) as nat);
  let l2 = rounds_after(n);
  let r = two_rounds();
  let m = l.len() as int;
  if n >= 3 { assert(l2 == l + quiet_round()); }
  assert forall |i: int| 0 <= i < m implies l[i] == #[trigger] l2[i] by { }
  assert(rl::is_prefix_of(l, l2)) by { assert(l =~= l2.subrange(0, m)); }
  let start = if n == 1 { 6int } else { m };
  let end = if n == 2 { 15int } else { start + 3 };
  assert(starts_with(l2, k_after(n))) by {
    assert forall |i: int| k_after(n) <= i < l2.len() implies is_quiet(#[trigger] l2[i]) by {
      if i < m { assert(is_quiet(l[i])); } else { assert(l2[i] == quiet_round()[i - m]); }
    }
  }
  if n < 3 {
    assert(l2[start] == r[start] && l2[start + 1] == r[start + 1] && l2[start + 2] == r[start + 2] && l2[end] == r[end]);
    if n == 2 { assert(l2[13] == r[13] && l2[14] == r[14]); }
  } else {
    let q = quiet_round();
    assert(l2[m] == q[0] && l2[m + 1] == q[1] && l2[m + 2] == q[2] && l2[m + 3] == q[3]);
  }
  assert forall |i: int| m <= i < start || end < i < l2.len() implies
    may_be_outside_a_park(#[trigger] l2[i]) && !re::is_park_end(l2[i]) by { assert(l2[i] == r[i]); }
  one_more_round(l, l2, start, end);
  timer_rules(l2, k_after(n));
  socket_rules(l2, k_after(n));
  wake_rules(l2, k_after(n));
}

proof fn rounds_rules(n: nat)
  ensures
    rounds_ok(n),
  decreases n,
{
  if n > 0 {
    rounds_rules((n - 1) as nat);
    rounds_grow(n);
  }
}

// === The task's log ===

/// Which event is where.
#[verifier::rlimit(60)]
proof fn task_does(n: nat, i: int)
  ensures
    task_after(n).len() == task_len_after(n),
    0 <= i < task_len_after(n) ==> ({
      let e = task_after(n)[i];
      &&& e == three_polls()[i]
      &&& is_reactor_operation(e) <==> i == 1 || i == 2 || i == 3 || i == 6 || i == 7
      &&& ue::is_register_io(e) <==> i == 1
      &&& ue::is_set_waker(e) <==> i == 2
      &&& ue::is_register_timer(e) <==> i == 3
      &&& ue::is_deregister_timer(e) <==> i == 6
      &&& ue::is_deregister_io(e) <==> i == 7
      &&& ue::is_pass_waker(e) <==> i == 8
      &&& !ue::is_defer(e)
      &&& ue::is_poll_begin(e) <==> i == 0 || i == 5 || i == 10
      &&& ue::is_poll_end_pending(e) <==> i == 4 || i == 9
    }),
{
}

/// The latest poll begins there.
proof fn poll_starts(n: nat)
  ensures
    ul::current_poll_start(task_after(n), 4) == 0,
    n >= 2 ==> ul::current_poll_start(task_after(n), 9) == 5,
    n >= 6 ==> ul::current_poll_start(task_after(n), 11) == 10,
{
  let l = task_after(n);
  assert forall |i: int| 0 <= i < l.len() implies (ue::is_poll_begin(#[trigger] l[i]) <==> i == 0 || i == 5 || i == 10) by {
    task_does(n, i);
  }
  task_does(n, 0);
  reveal_with_fuel(ul::find_last_poll_begin, 6);
}

#[verifier::rlimit(100)]
proof fn task_rules(n: nat)
  ensures
    utilities_inv(task_after(n)),
{
  let l = task_after(n);
  let p = three_polls();
  assert forall |i: int| 0 <= i < l.len() implies #[trigger] l[i] == p[i] by { task_does(n, i); }
  poll_starts(n);
  task_does(n, 0);
  let wake = wakeup_guarantee();
  assert forall |i: int| #[trigger] (wake.acceptance)(l, i) implies (wake.validity)(l, i) by {
    task_does(n, i);
    if i == 4 {
      assert(ul::in_current_poll_cycle(l, 2, 4) && ue::is_succ_set_waker(l[2]));
      assert(ul::has_waker_set_in_current_poll(l, 5, 4));
      assert(ue::is_register_io(l[1]));
      assert(ul::is_io_active(l, 5, 4)) by {
        assert forall |j: int| 0 <= j < 4 implies !ue::is_deregister_io(#[trigger] l[j]) by { task_does(n, j); }
      }
    } else {
      assert(ul::in_current_poll_cycle(l, 8, 9) && ue::is_pass_waker(l[8]));
    }
  }
  let own = resource_ownership();
  assert forall |i: int| #[trigger] (own.acceptance)(l, i) implies (own.validity)(l, i) by {
    task_does(n, i);
    assert(ue::is_register_io(l[1]));
    if i == 2 {
      assert(io_active_before(l, 5, 2));
    } else if i == 6 {
      assert(ue::is_register_timer(l[3]));
      assert forall |j: int| 0 <= j < 6 implies !ue::is_deregister_timer(#[trigger] l[j]) by { task_does(n, j); }
    } else {
      assert forall |j: int| 0 <= j < 7 implies !ue::is_deregister_io(#[trigger] l[j]) by { task_does(n, j); }
    }
  }
}

/// After the second poll the task waits for no timer and no socket of its own.
proof fn no_timer_nor_socket(n: nat)
  requires
    n >= 2,
  ensures
    ({
      let l = task_after(n);
      let last = l.len() - 1;
      &&& forall |i: int| ul::in_current_poll_cycle(l, i, last) && 0 <= i < l.len() ==>
            !ue::is_register_timer(#[trigger] l[i]) && !ue::is_set_waker(l[i])
      &&& forall |rid: ue::RID| !#[trigger] ul::has_waker_set_in_current_poll(l, rid, last)
      &&& forall |rid: ue::RID| !#[trigger] ul::has_timer_registered_in_current_poll(l, rid, last)
    }),
{
  let l = task_after(n);
  let last = l.len() - 1;
  task_does(n, 0);
  poll_starts(n);
  assert forall |i: int| ul::in_current_poll_cycle(l, i, last) && 0 <= i < l.len() implies
    !ue::is_register_timer(#[trigger] l[i]) && !ue::is_set_waker(l[i]) by { task_does(n, i); }
}

proof fn never_yields(n: nat)
  ensures
    !ul::has_defer_in_current_poll(task_after(n), task_after(n).len() - 1),
{
  let l = task_after(n);
  let last = l.len() - 1;
  task_does(n, 0);
  if ul::has_defer_in_current_poll(l, last) {
    let j = choose |j: int| #![trigger l[j]] ul::in_current_poll_cycle(l, j, last) && ue::is_defer(l[j]);
    task_does(n, j);
  }
}

// === The task's log and the reactor's fit together ===

/// The event of the reactor for operation i of the task.
spec fn event_of(i: int) -> int {
  if i == 1 { 1 } else if i == 2 { 4 } else if i == 3 { 5 } else if i == 6 { 16 } else { 18 }
}

#[verifier::rlimit(60)]
proof fn matches_only(n: nat, i: int, j: int)
  requires
    n >= 1,
    0 <= i < task_after(n).len(),
    0 <= j < rounds_after(n).len(),
  ensures
    succ_reactor_event_matches_task_operation(rounds_after(n)[j], task_after(n)[i])
      <==> is_reactor_operation(task_after(n)[i]) && j == event_of(i),
{
  rounds_rules(n);
  task_does(n, i);
  what_is_at(rounds_after(n), k_after(n), j);
  if j < k_after(n) { assert(rounds_after(n)[j] == two_rounds()[j]); }
}

/// The operation of the task for each event that a task caused.
proof fn event_has_operation(n: nat, j: int) -> (i: int)
  requires
    n >= 1,
    0 <= j < rounds_after(n).len(),
    is_task_initiated_reactor_event(rounds_after(n)[j]),
  ensures
    0 <= i < task_after(n).len(),
    n >= 2 && j >= 10 ==> i >= 5,
    succ_reactor_event_matches_task_operation(rounds_after(n)[j], task_after(n)[i]),
{
  rounds_rules(n);
  what_is_at(rounds_after(n), k_after(n), j);
  let i = if j == 1 { 1int } else if j == 4 { 2 } else if j == 5 { 3 } else if j == 16 { 6 } else { 7 };
  task_does(n, i);
  matches_only(n, i, j);
  i
}

#[verifier::rlimit(100)]
proof fn task_and_reactor_fit(tid: TaskId, limits: Limits, n: nat)
  requires
    n >= 1,
  ensures
    action_mediation_state(after(tid, limits, n).view_with_others(1)),
{
  let st = after(tid, limits, n);
  let s = st.view_with_others(1);
  assert(st.workers[1] == worker_logs_after(tid, n));
  assert(s.task_logs =~= Map::empty().insert(tid, task_after(n)));
  let t = s.task_logs[tid];
  let r = s.reactor_log;
  assert(t == task_after(n) && r == rounds_after(n));
  rounds_rules(n);
  assert forall |i: int, j: int| #![trigger succ_reactor_event_matches_task_operation(r[j], t[i])]
    0 <= i < t.len() && 0 <= j < r.len() implies
    (succ_reactor_event_matches_task_operation(r[j], t[i]) <==> is_reactor_operation(t[i]) && j == event_of(i)) by {
    matches_only(n, i, j);
  }
  assert forall |i: int| 0 <= i < t.len() && is_reactor_operation(#[trigger] t[i]) implies
    0 <= event_of(i) < r.len() && succ_reactor_event_matches_task_operation(r[event_of(i)], t[i])
      && (i == 1 || i == 2 || i == 3 || i == 6 || i == 7) by {
    task_does(n, i);
    matches_only(n, i, event_of(i));
  }
  assert forall |j: int| 0 <= j < r.len() && is_task_initiated_reactor_event(#[trigger] r[j]) implies
    exists |u: TaskId, i: int| s.task_logs.contains_key(u) && 0 <= i < s.task_logs[u].len()
      && succ_reactor_event_matches_task_operation(r[j], s.task_logs[u][i]) by {
    let i = event_has_operation(n, j);
    assert(s.task_logs.contains_key(tid) && succ_reactor_event_matches_task_operation(r[j], s.task_logs[tid][i]));
  }
  assert(reactor_registration_to_task_exists(s)) by {
    assert forall |j: int| #![trigger r[j]] 0 <= j < r.len()
      && (re::is_succ_register_timer(r[j]) || re::is_succ_io_syscall_register(r[j])) implies
      is_task_initiated_reactor_event(r[j]) by { }
  }
  intro_monotonic_task_reactor_alignment(s);
  assert(succ_deregister_by_owner(s)) by { reveal(succ_deregister_by_owner); }
  assert(succ_deregister_io_by_owner(s)) by { reveal(succ_deregister_io_by_owner); }
  assert(deregister_matches_own_registration(s)) by {
    reveal(deregister_matches_own_registration);
    assert forall |a: int, b: int, ra: int, rb: int| #![auto]
      0 <= a < b && b < t.len() && ue::is_register_timer(t[a]) && ue::is_deregister_timer(t[b])
        && 0 <= ra < r.len() && 0 <= rb < r.len()
        && succ_reactor_event_matches_task_operation(r[ra], t[a])
        && succ_reactor_event_matches_task_operation(r[rb], t[b]) implies rl::timer_active_at(r, ra, rb) by {
      task_does(n, a);
      task_does(n, b);
      what_is_at(r, k_after(n), 5);
      assert(r[5] == two_rounds()[5]);
      assert forall |j: int| 5 < j < 16 implies !#[trigger] rl::timer_retired_at(r, 7, j) by {
        what_is_at(r, k_after(n), j);
        if j == 14 { assert(r[14] == two_rounds()[14]); }
        rl::not_timer_retired(r, 7, j);
      }
    }
  }
  assert(deregister_io_matches_own_registration(s)) by {
    reveal(deregister_io_matches_own_registration);
    assert forall |a: int, b: int, ra: int, rb: int| #![auto]
      0 <= a < b && b < t.len() && ue::is_register_io(t[a]) && ue::is_deregister_io(t[b])
        && 0 <= ra < r.len() && 0 <= rb < r.len()
        && succ_reactor_event_matches_task_operation(r[ra], t[a])
        && succ_reactor_event_matches_task_operation(r[rb], t[b]) implies rl::io_syscall_active_at(r, ra, rb) by {
      task_does(n, a);
      task_does(n, b);
      assert forall |j: int| 1 < j < 18 implies !rl::io_syscall_deregistered_at(r, j) by { what_is_at(r, k_after(n), j); }
    }
  }
}

proof fn last_poll_is(tid: TaskId, n: nat)
  ensures
    n == 0 ==> !has_poll_for_id(worker_after(tid, n), tid),
    1 <= n < 6 ==> last_poll_is_pending(worker_after(tid, n), tid),
    n >= 1 ==> 0 <= last_poll_idx_for_id(worker_after(tid, n), tid) < worker_after(tid, n).len(),
    n >= 6 ==> !last_poll_is_pending(worker_after(tid, n), tid) && task_polled_to_ready(worker_after(tid, n), tid),
    forall |t: TaskId| t != tid ==> !#[trigger] has_poll_for_id(worker_after(tid, n), t),
{
  let l = worker_after(tid, n);
  worker_rules(tid, n, 1);
  assert forall |t: TaskId| t != tid implies !#[trigger] has_poll_for_id(l, t) by {
    if has_poll_for_id(l, t) {
      let i = choose |i: int| #![trigger l[i]] 0 <= i < l.len() && is_poll_task_for_id_at(l, i, t);
      assert(is_poll_task_at(l, i));
    }
  }
  if n >= 1 {
    let p = if n < 2 { 2int } else if n < 6 { 12 } else { 33 };
    assert(is_poll_task_for_id_at(l, p, tid) && l[p] == l[p]);
    assert(has_poll_for_id(l, tid));
    last_poll_idx_properties(l, tid);
    let last = last_poll_idx_for_id(l, tid);
    assert(is_poll_task_at(l, last));
    assert(last == p) by { if last < p { assert(!is_poll_task_for_id_at(l, p, tid)); } }
    if n >= 6 { assert(is_poll_ready_for_id_at(l, p, tid) && l[p] == l[p]); }
  }
}

// === Each state of the run ===

proof fn what_the_queue_has(tid: TaskId, n: nat)
  ensures
    waiting(worker_logs_after(tid, n)) == if n == 0 || n == 5 { seq![tid] } else { seq![] },
{
  let whole = queue_events(tid, 5);
  let q = |k: int| queue_events(tid, k);
  assert(q(0) =~= seq![]);
  assert(q(1).drop_last() =~= q(0) && q(2).drop_last() =~= q(1) && q(3).drop_last() =~= q(2));
  assert(q(4).drop_last() =~= q(3) && q(5).drop_last() =~= q(4));
  assert(joined_ids(q(1)) =~= seq![tid]) by { reveal_with_fuel(joined_ids, 2); }
  assert(joined_ids(q(2)) =~= seq![tid]);
  assert(joined_ids(q(3)) =~= seq![tid, tid]);
  assert(joined_ids(q(4)) =~= seq![tid, tid]);
  assert(joined_ids(q(5)) =~= seq![tid, tid, tid]);
  worker_counts(tid, n);
  assert(waiting(worker_logs_after(tid, n)) =~= if n == 0 || n == 5 { seq![tid] } else { seq![] });
}

/// At the end of tick 4 the wake is won, but the task has not joined.
proof fn held_up(tid: TaskId)
  ensures
    on_its_way_since(queue_events(tid, 4), 3, tid),
{
}

proof fn all_belongs_to_worker_1(tid: TaskId, limits: Limits, n: nat)
  ensures
    forall |t: TaskId| #[trigger] owns(after(tid, limits, n), 1, t) <==> t == tid,
    wakes_go_to_owner(after(tid, limits, n), 1),
{
  let s = after(tid, limits, n);
  assert(s.workers[1] == worker_logs_after(tid, n));
  assert(s.workers[1].queue[0] == joined(tid, How::Spawned));
}

proof fn others_are_in_time(tid: TaskId, limits: Limits, n: nat)
  requires
    n >= 1,
    limits.max_wake_ticks >= 5,
  ensures
    woken_task_joins_in_time(after(tid, limits, n), 1, tid),
    somebody_wakes_in_time(after(tid, limits, n), 1, tid),
{
  let s = after(tid, limits, n);
  let l = worker_after(tid, n);
  let q = queue_events(tid, queue_len_after(n));
  assert(s.workers[1] == worker_logs_after(tid, n));
  what_the_queue_has(tid, n);
  last_poll_is(tid, n);
  if n < 5 {
    few_ends(tid, n, last_poll_idx_for_id(l, tid));
  } else {
    assert(joins_woken_at(q, 2, tid) && joins_woken_at(q, 4, tid));
    if n == 5 { assert(waiting(s.workers[1])[0] == tid); }
  }
  assert forall |i: int| #[trigger] is_waking_at(l, i, tid) && count_tick_ends_after(l, i) >= limits.max_wake_ticks implies
    !on_its_way_since(q, copied(l.take(i)).len() as int, tid) by {
    few_ends(tid, n, i);
    let at = copied(l.take(i)).len() as int;
    if on_its_way_since(q, at, tid) { assert(at == 1 || at == 3); }
  }
}

#[verifier::rlimit(60)]
proof fn timers_and_sockets_ok(tid: TaskId, limits: Limits, n: nat)
  requires
    n >= 1,
    enough_for_this_run(limits),
  ensures
    timers_behave(after(tid, limits, n).view(1), tid),
    sockets_behave(after(tid, limits, n).view(1), tid),
{
  let v = after(tid, limits, n).view(1);
  assert(after(tid, limits, n).workers[1] == worker_logs_after(tid, n));
  let r = v.reactor_log;
  assert(r == rounds_after(n) && v.task_logs[tid] == task_after(n));
  let k = k_after(n);
  rounds_rules(n);
  if n >= 2 {
    no_timer_nor_socket(n);
    task_does(n, 0);
  } else {
    let e = two_rounds();
    assert(r[8] == e[8] && r[7] == e[7] && r[6] == e[6] && r[9] == e[9] && r[5] == e[5] && r[4] == e[4]);
    looks_counted(r, 5);
    looks_counted(r, 6);
    looks_counted(r, 7);
    looks_counted(r, 8);
    looks_counted(r, 9);
    looks_counted(r, 10);
    reveal_with_fuel(count_poll_events_in_range, 7);
    last_waker_is(r, k, 10);
    assert forall |j: int| !rl::io_syscall_deregistered_at(r, j) && !rl::is_succ_deregister_timer_at(r, j) by {
      what_is_at(r, k, j);
    }
    assert forall |reg: int| #[trigger] is_timer_of(v, tid, reg) implies reg == 5 by { what_is_at(r, k, reg); }
    assert forall |rid: ResourceIdView| #[trigger] is_awaited_by(v, tid, rid) implies rid == 5 by {
      let t = v.task_logs[tid];
      let j = choose |j: int| #![trigger t[j]] ul::in_current_poll_cycle(t, j, t.len() - 1) && ue::is_succ_set_waker(t[j])
        && ue::get_resource_id(t[j]) == Some(rid);
      task_does(n, j);
    }
  }
}

#[verifier::rlimit(60)]
proof fn this_state_is_ok(tid: TaskId, limits: Limits, n: nat)
  requires
    n >= 1,
    enough_for_this_run(limits),
  ensures
    runtime_ok(after(tid, limits, n), 1),
    environment_ok(after(tid, limits, n), 1, tid),
{
  let s = after(tid, limits, n);
  let v = s.view(1);
  let l = s.workers[1];
  assert(l == worker_logs_after(tid, n));
  all_belongs_to_worker_1(tid, limits, n);
  what_the_queue_has(tid, n);
  worker_counts(tid, n);
  worker_rules(tid, n, limits.per_tick);
  rounds_rules(n);
  task_and_reactor_fit(tid, limits, n);
  task_rules(n);
  last_poll_is(tid, n);
  others_are_in_time(tid, limits, n);
  timers_and_sockets_ok(tid, limits, n);
  assert(copy_is_right(l)) by { assert(copied(l.worker) =~= l.queue.subrange(0, seen_after(n))); }
  assert(observation_consistency_state(v)) by {
    assert(v.task_logs.contains_key(tid));
    if n < 6 { task_does(n, task_len_after(n) - 1); }
  }
}

// === Each step ===

#[verifier::rlimit(60)]
proof fn nobody_called_the_waker(tid: TaskId, limits: Limits, n: nat)
  ensures
    !waker_was_called(after(tid, limits, n).view(1), tid),
{
  let s = after(tid, limits, n);
  let v = s.view(1);
  assert(s.workers[1] == worker_logs_after(tid, n));
  last_poll_is(tid, n);
  if 1 <= n < 6 {
    never_yields(n);
    rounds_rules(n);
    reveal(reactor_wake_arrival);
    if n == 1 {
      assert forall |i: int| !rl::is_wake_task_at(v.reactor_log, i) by { what_is_at(v.reactor_log, 10, i); }
    } else {
      no_timer_nor_socket(n);
    }
  }
}

#[verifier::rlimit(100)]
proof fn these_logs_grow_together(tid: TaskId, limits: Limits, n: nat)
  requires
    n >= 1,
  ensures
    action_mediation_step(after(tid, limits, (n - 1) as nat).view_with_others(1), after(tid, limits, n).view_with_others(1)),
    observation_consistency_step(after(tid, limits, (n - 1) as nat).view(1), after(tid, limits, n).view(1)),
{
  let before = (n - 1) as nat;
  let (a, b) = (after(tid, limits, before), after(tid, limits, n));
  let (s, s2) = (a.view_with_others(1), b.view_with_others(1));
  assert(a.workers[1] == worker_logs_after(tid, before) && b.workers[1] == worker_logs_after(tid, n));
  assert(s.task_logs =~= a.workers[1].tasks);
  assert(s2.task_logs =~= b.workers[1].tasks);
  let t = s2.task_logs[tid];
  let r = s2.reactor_log;
  let (old_t, old_r) = (if n == 1 { 0 } else { task_len_after(before) }, s.reactor_log.len() as int);
  rounds_rules(before);
  rounds_rules(n);
  worker_rules(tid, before, 1);
  worker_rules(tid, n, 1);
  task_does(n, 0);
  task_does(before, 0);
  assert forall |i: int| 0 <= i < t.len() && is_reactor_operation(#[trigger] t[i]) implies
    0 <= event_of(i) < r.len() && succ_reactor_event_matches_task_operation(r[event_of(i)], t[i])
      && (i >= old_t <==> event_of(i) >= old_r) by {
    task_does(n, i);
    matches_only(n, i, event_of(i));
  }
  assert forall |i: int, j: int| #![trigger succ_reactor_event_matches_task_operation(r[j], t[i])]
    0 <= i < t.len() && 0 <= j < r.len() && succ_reactor_event_matches_task_operation(r[j], t[i]) implies
    is_reactor_operation(t[i]) && j == event_of(i) && (i == 1 || i == 2 || i == 3 || i == 6 || i == 7) by {
    matches_only(n, i, j);
    task_does(n, i);
  }
  assert forall |j: int| old_r <= j < r.len() && is_task_initiated_reactor_event(#[trigger] r[j]) implies
    exists |u: TaskId, i: int| s2.task_logs.contains_key(u) && old_t <= i < s2.task_logs[u].len() && u == tid
      && succ_reactor_event_matches_task_operation(r[j], s2.task_logs[u][i]) by {
    what_is_at(r, k_after(n), j);
    let i = event_has_operation(n, j);
    assert(s2.task_logs.contains_key(tid) && succ_reactor_event_matches_task_operation(r[j], s2.task_logs[tid][i]));
  }
  // Ticks 1, 2 and 6 have a poll.
  let (l, l2) = (s.executor_log, s2.executor_log);
  assert forall |i: int, u: TaskId| #![trigger l2[i], s2.task_logs[u]]
    l.len() <= i < l2.len() && is_poll_task_for_id_at(l2, i, u) implies
    u == tid && (n == 1 && i == 2 || n == 2 && i == 12 || n == 6 && i == 33) by {
    assert(is_poll_task_at(l2, i));
  }
  if n == 1 { assert(is_poll_task_for_id_at(l2, 2, tid) && l2[2] == l2[2]); }
  if n == 2 { assert(is_poll_task_for_id_at(l2, 12, tid) && l2[12] == l2[12]); }
  if n == 6 { assert(is_poll_task_for_id_at(l2, 33, tid) && l2[33] == l2[33]); }
  task_does(n, t.len() - 1);
}

#[verifier::rlimit(60)]
proof fn one_step_of_this_run(tid: TaskId, limits: Limits, n: nat)
  requires
    n >= 1,
    enough_for_this_run(limits),
  ensures
    one_tick_of(after(tid, limits, (n - 1) as nat), after(tid, limits, n), 1),
{
  let before = (n - 1) as nat;
  let (s, s2) = (after(tid, limits, before), after(tid, limits, n));
  let (l, l2) = (s.workers[1], s2.workers[1]);
  assert(l == worker_logs_after(tid, before) && l2 == worker_logs_after(tid, n));
  this_state_is_ok(tid, limits, n);
  worker_rules(tid, before, limits.per_tick);
  worker_grows(tid, n, limits.per_tick);
  worker_counts(tid, n);
  rounds_rules(before);
  rounds_grow(n);
  these_logs_grow_together(tid, limits, n);
  assert(l.queue.is_prefix_of(l2.queue)) by { assert(l.queue =~= l2.queue.subrange(0, l.queue.len() as int)); }
  assert(l.queue.is_prefix_of(copied(l2.worker))) by {
    assert(l.queue =~= copied(l2.worker).subrange(0, l.queue.len() as int));
  }
  assert(task_logs_grow(l.tasks, l2.tasks)) by { task_does(n, 0); task_does(before, 0); }
  assert(logs_grow(s, s2)) by {
    assert forall |v: Wid| 0 <= v < s.workers.len() implies worker_logs_grow(s.workers[v], #[trigger] s2.workers[v]) by {
      if v == 0 { assert(s.workers[0] == s2.workers[0]); }
    }
  }
  assert(called_wakers_wake(s, s2, 1)) by {
    all_belongs_to_worker_1(tid, limits, before);
    nobody_called_the_waker(tid, limits, before);
  }
}

// === The run ===

pub proof fn this_run_of_any_length(tid: TaskId, limits: Limits, n: nat)
  requires
    enough_for_this_run(limits),
  ensures
    runs(two_workers(tid, limits), after(tid, limits, n), 1, tid, n),
  decreases n,
{
  let start = two_workers(tid, limits);
  let step = |a: RuntimeState, b: RuntimeState| one_tick_of(a, b, 1);
  let env = |a: RuntimeState, t: TaskId| environment_ok(a, 1, t);
  if n == 0 {
    assert(queue_events(tid, 1) =~= start.workers[1].queue);
    assert(worker_logs_after(tid, 0) == start.workers[1]);
    assert(after(tid, limits, 0).workers =~= start.workers);
    theorem_has_a_start(tid, limits);
    env_progress_n_zero(step, start, env, tid);
  } else {
    let before = (n - 1) as nat;
    this_run_of_any_length(tid, limits, before);
    one_step_of_this_run(tid, limits, n);
    this_state_is_ok(tid, limits, n);
    env_progress_n_step(step, start, after(tid, limits, before), after(tid, limits, n), before, env, tid);
  }
}

/// All that the theorem assumes holds in this run, too. The task is finished at its end. On the way a socket woke it, it
/// dropped a timeout before its time, and it was woken by another thread but not in the queue at the end of tick 4.
pub proof fn the_assumptions_can_hold_with_a_socket(tid: TaskId, limits: Limits)
  requires
    enough_for_this_run(limits),
  ensures
    ({
      let start = two_workers(tid, limits);
      let end = after(tid, limits, ticks_to_finish(limits, 0));
      let held = after(tid, limits, 4).workers[1];
      let r = end.workers[1].reactor;
      &&& theorem_applies(start, 1, tid, 0)
      &&& runs(start, end, 1, tid, ticks_to_finish(limits, 0))
      &&& task_polled_to_ready(end.workers[1].worker, tid)
      &&& r.len() >= 20 && re::is_io_event_ready(r[13]) && re::is_wake_task(r[14]) && re::is_succ_deregister_timer(r[16])
      &&& waits_only_for_task_wake(held.tasks[tid])
      &&& !waiting(held).contains(tid) && on_its_way_since(held.queue, 3, tid)
    }),
{
  let n = ticks_to_finish(limits, 0);
  theorem_has_a_start(tid, limits);
  this_run_of_any_length(tid, limits, n);
  assert(n >= 6) by {
    assert(limits.max_polls * ticks_between_polls(limits) >= 3 * 4) by (nonlinear_arith)
      requires limits.max_polls >= 3, ticks_between_polls(limits) >= 4;
  }
  last_poll_is(tid, n);
  rounds_rules(n);
  let r = rounds_after(n);
  what_is_at(r, 20, 13);
  what_is_at(r, 20, 14);
  what_is_at(r, 20, 16);
  assert(after(tid, limits, n).workers[1] == worker_logs_after(tid, n));
  assert(after(tid, limits, 4).workers[1] == worker_logs_after(tid, 4));
  what_the_queue_has(tid, 4);
  held_up(tid);
  let t = task_after(4);
  task_does(4, 8);
  poll_starts(4);
  no_timer_nor_socket(4);
  never_yields(4);
  assert(ul::in_current_poll_cycle(t, 8, 9) && ue::is_pass_waker(t[8]));
}

}
