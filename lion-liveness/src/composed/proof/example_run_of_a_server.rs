use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use crate::composed::proof::example::*;
#[cfg(verus_keep_ghost)]
use crate::composed::proof::{example_run::*, example_run_with_a_socket::quiet_round};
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
use crate::utilities::invariants::wakeup_guarantee::*;
use crate::utilities::spec::{events as ue, log as ul};

// A third run that keeps to everything that the theorem assumes: the usual server. The future of `block_on` accepts
// connections, and spawns a task for each. So each task uses a socket that it did not open.
//
// The run starts after the first tick of worker 1. The future of `block_on` has opened the listener, socket 5. A client has
// come, so the future has accepted connection 6 and spawned task tid for it. It waits for the next client. The ticks of worker 1
// from there on:
//   1. The worker polls tid, which waits until it can read connection 6. Another client comes: the future of
//      `block_on` accepts connection 7, spawns a second task, and waits again.
//   2. The worker polls the second task, which waits for connection 7. Then connection 6 gets data. The reactor wakes
//      tid, and the worker polls it again. tid reads, and waits for more on the same connection.
//   3. More data comes. tid is woken and polled. It drops connection 6 and is finished.
//   4 and later: nothing to do. The second task waits for its idle client for ever.
//
// Worker 0 hangs in the middle of a tick all along.

verus! {

// === The logs after n ticks ===

/// The task of the second client.
pub open spec fn second(tid: TaskId) -> TaskId { tid + 1 }

/// What worker 1 logs in its n-th tick from the start of the run. Tick 0 was before.
pub open spec fn server_tick(tid: TaskId, n: nat) -> ExecutorLog {
  if n == 1 {
    seq![
      tick_begins(), ExecutorEvent::Queue(joined(tid, How::Spawned)), polled(tid, PollResult::Pending), nothing_there(),
      sleeps(), nothing_there(), tick_ends(),
    ]
  } else if n == 2 {
    seq![
      tick_begins(), ExecutorEvent::Queue(joined(second(tid), How::Spawned)), polled(second(tid), PollResult::Pending),
      nothing_there(), sleeps(), ExecutorEvent::Queue(QueueEvent::Waking(tid)), ExecutorEvent::Queue(joined(tid, How::Woken)),
      polled(tid, PollResult::Pending), nothing_there(), tick_ends(),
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

pub open spec fn server_worker(tid: TaskId, n: nat) -> ExecutorLog
  decreases n,
{
  if n == 0 { server_tick(tid, 0) } else { server_worker(tid, (n - 1) as nat) + server_tick(tid, n) }
}

pub open spec fn server_queue(tid: TaskId, k: int) -> Seq<QueueEvent> {
  seq![
    joined(tid, How::Spawned), joined(second(tid), How::Spawned), QueueEvent::Waking(tid), joined(tid, How::Woken),
    QueueEvent::Waking(tid), joined(tid, How::Woken),
  ].take(k)
}

/// The queue is ahead of worker 1 by the task that the future of `block_on` has just spawned.
pub open spec fn server_queue_len(n: nat) -> int { if n < 1 { 1 } else if n < 2 { 2 } else if n < 3 { 4 } else { 6 } }

pub open spec fn server_seen(n: nat) -> int { if n < 1 { 0 } else if n < 2 { 1 } else if n < 3 { 4 } else { 6 } }

pub open spec fn opens(source: int, rid: ResourceIdView, step: int) -> re::ReactorEvent {
  let can_read = (true, false);
  if step == 0 {
    re::ReactorEvent::Inbound(re::InboundCall::RegisterIoResource { source, interest: can_read, result: None })
  } else if step == 1 {
    re::ReactorEvent::Outbound(re::OutboundCall::RegisterIoResource {
      source, resource_id: rid, interest: can_read, result: IoResultView::Ok(()) })
  } else {
    re::ReactorEvent::Inbound(re::InboundCall::RegisterIoResource {
      source, interest: can_read, result: Some(IoResultView::Ok(rid)) })
  }
}

/// Somebody waits until it can read rid.
pub open spec fn waits_for(rid: ResourceIdView, waker: WakerView, step: int) -> re::ReactorEvent {
  re::ReactorEvent::Inbound(re::InboundCall::SetWaker {
    resource_id: rid, interest: (true, false), waker, result: if step == 0 { None } else { Some(IoResultView::Ok(())) } })
}

/// A round in which rid can be read, and the reactor calls this waker.
pub open spec fn ready_round(rid: ResourceIdView, waker: WakerView, step: int) -> re::ReactorEvent {
  if step == 0 {
    round_begins()
  } else if step == 1 {
    clock_shows(1)
  } else if step == 2 {
    re::ReactorEvent::Outbound(re::OutboundCall::PollEvents { timeout: None, result: IoResultView::Ok(1) })
  } else if step == 3 {
    re::ReactorEvent::Outbound(re::OutboundCall::IoEventReady {
      event: IoEventView { resource_id: rid, readable: true, writable: false } })
  } else if step == 4 {
    re::ReactorEvent::Outbound(re::OutboundCall::WakeTask { waker, source_rid: rid })
  } else {
    round_ends()
  }
}

/// The reactor's events before it gets quiet. Waker 1 is that of `block_on`, 3 that of tid, 4 that of the second task.
pub open spec fn server_event(i: int) -> re::ReactorEvent {
  if i < 3 { opens(1, 5, i) }
  else if i < 5 { waits_for(5, 1, i - 3) }
  else if i < 11 { ready_round(5, 1, i - 5) }
  else if i < 14 { opens(2, 6, i - 11) }
  else if i < 16 { waits_for(5, 1, i - 14) }
  // Tick 1.
  else if i < 18 { waits_for(6, 3, i - 16) }
  else if i < 24 { ready_round(5, 1, i - 18) }
  else if i < 27 { opens(3, 7, i - 24) }
  else if i < 29 { waits_for(5, 1, i - 27) }
  // Tick 2.
  else if i < 31 { waits_for(7, 4, i - 29) }
  else if i < 37 { ready_round(6, 3, i - 31) }
  else if i < 39 { waits_for(6, 3, i - 37) }
  // Tick 3.
  else if i < 45 { ready_round(6, 3, i - 39) }
  else if i == 45 { re::ReactorEvent::Inbound(re::InboundCall::DeregisterIoResource { resource_id: 6, result: None }) }
  else if i == 46 {
    re::ReactorEvent::Outbound(re::OutboundCall::DeregisterIoResource {
      source: 2, resource_id: 6, result: IoResultView::Ok(()) })
  } else {
    re::ReactorEvent::Inbound(re::InboundCall::DeregisterIoResource {
      resource_id: 6, result: Some(IoResultView::Ok(())) })
  }
}

pub open spec fn busy_until(n: nat) -> int { if n < 1 { 16 } else if n < 2 { 29 } else if n < 3 { 39 } else { 48 } }

pub open spec fn server_reactor(n: nat) -> rl::Log
  decreases n,
{
  if n <= 3 { Seq::new(busy_until(n) as nat, |i: int| server_event(i)) } else { server_reactor((n - 1) as nat) + quiet_round() }
}

pub open spec fn reads(rid: ue::RID) -> ue::UtilityEvent {
  ue::UtilityEvent::Outbound(ue::OutboundCall::SetWaker { resource_id: rid, interest: ue::Interest::Readable, result: Some(()) })
}

/// What tid does in its three polls. It never opens the connection.
pub open spec fn handler_polls() -> ul::Log {
  seq![
    ue::UtilityEvent::Inbound(ue::InboundCall::Poll { result: None }),
    reads(6),
    ue::UtilityEvent::Inbound(ue::InboundCall::Poll { result: Some(ue::PollResult::Pending) }),
    ue::UtilityEvent::Inbound(ue::InboundCall::Poll { result: None }),
    reads(6),
    ue::UtilityEvent::Inbound(ue::InboundCall::Poll { result: Some(ue::PollResult::Pending) }),
    ue::UtilityEvent::Inbound(ue::InboundCall::Poll { result: None }),
    ue::UtilityEvent::Outbound(ue::OutboundCall::DeregisterIo { resource_id: 6 }),
    ue::UtilityEvent::Inbound(ue::InboundCall::Poll { result: Some(ue::PollResult::Ready) }),
  ]
}

pub open spec fn handler_len(n: nat) -> int { if n < 2 { 3 } else if n < 3 { 6 } else { 9 } }

pub open spec fn handler_log(n: nat) -> ul::Log { handler_polls().take(handler_len(n)) }

pub open spec fn second_polls() -> ul::Log {
  seq![
    ue::UtilityEvent::Inbound(ue::InboundCall::Poll { result: None }),
    reads(7),
    ue::UtilityEvent::Inbound(ue::InboundCall::Poll { result: Some(ue::PollResult::Pending) }),
  ]
}

pub open spec fn server_tasks(tid: TaskId, n: nat) -> Map<TaskId, ul::Log> {
  if n == 0 {
    Map::empty()
  } else if n == 1 {
    Map::empty().insert(tid, handler_log(n))
  } else {
    Map::empty().insert(second(tid), second_polls()).insert(tid, handler_log(n))
  }
}

pub open spec fn server_events(tid: TaskId, n: nat) -> Map<(TaskId, int), int> {
  let one = Map::empty().insert((tid, 1int), 17int);
  let two = one.insert((second(tid), 1int), 30int).insert((tid, 4int), 38int);
  if n == 0 { Map::empty() } else if n == 1 { one } else if n == 2 { two } else { two.insert((tid, 7int), 46int) }
}

pub open spec fn server_logs(tid: TaskId, n: nat) -> WorkerLogs {
  WorkerLogs {
    queue: server_queue(tid, server_queue_len(n)),
    worker: server_worker(tid, n),
    reactor: server_reactor(n),
    tasks: server_tasks(tid, n),
    events: server_events(tid, n),
  }
}

pub open spec fn server_after(tid: TaskId, limits: Limits, n: nat) -> RuntimeState {
  RuntimeState { workers: two_workers(tid, limits).workers.update(1, server_logs(tid, n)), limits }
}

pub open spec fn enough_for_the_server(limits: Limits) -> bool {
  limits.per_tick >= 2 && limits.max_local_q >= 1 && limits.max_polls >= 3 && limits.max_io_rounds >= 2
}

// === The worker's log ===

spec fn is_poll_place(n: nat, i: int) -> bool { n >= 1 && i == 7 || n >= 2 && (i == 14 || i == 19) || n >= 3 && i == 27 }

spec fn server_polls_are(tid: TaskId, n: nat) -> bool {
  let l = server_worker(tid, n);
  &&& n == 0 ==> l.len() == 5
  &&& n == 1 ==> l.len() == 12
  &&& n == 2 ==> l.len() == 22
  &&& n >= 3 ==> l.len() >= 30 && l[27] == polled(tid, PollResult::Ready(()))
  &&& n >= 1 ==> l.len() >= 12 && l[6] == ExecutorEvent::Queue(joined(tid, How::Spawned))
        && l[7] == polled(tid, PollResult::Pending)
  &&& n >= 2 ==> l.len() >= 22 && l[14] == polled(second(tid), PollResult::Pending) && l[19] == polled(tid, PollResult::Pending)
  &&& forall |i: int| #[trigger] is_poll_task_at(l, i) ==> is_poll_place(n, i)
  &&& fifo_queue_at(l, l.len() as int).len() == 0
}

/// The poll at p takes t, which is alone in the queue and was only pending before.
proof fn server_poll_is_right(t: TaskId, l: ExecutorLog, p: int, spawned: int)
  requires
    0 <= spawned < p < l.len(),
    l[spawned] == ExecutorEvent::Queue(joined(t, How::Spawned)),
    l[p] == polled(t, get_poll_result(l[p])) && !(get_poll_result(l[p]) is Invalid),
    fifo_queue_at(l, p) == seq![t],
    forall |i: int| 0 <= i < p && #[trigger] is_poll_task_at(l, i) ==> get_poll_result(l[i]) == PollResult::<()>::Pending,
  ensures
    (fifo_task_selection().validity)(l, p),
    (valid_task_polling().validity)(l, p),
{
  assert(poll_ok_at(l, p, t, 1));
  assert(spawns(l[spawned], t));
  assert(tid_was_spawned_before(l, p, t));
  assert(!tid_returned_ready_before(l, p, t)) by {
    assert forall |j: int| 0 <= j < p && is_poll_task_at(l, j) implies
      get_poll_result(#[trigger] l[j]) == PollResult::<()>::Pending by { }
  }
}

proof fn first_tick_is_right(tid: TaskId, per_tick: nat)
  ensures
    server_polls_are(tid, 0),
    executor_inv(server_worker(tid, 0), per_tick),
{
  let l: ExecutorLog = seq![];
  let l2 = server_worker(tid, 0);
  assert(executor_inv(l, per_tick));
  assert(fifo_queue_at(l2, 0) =~= seq![]);
  assert(fifo_queue_at(l2, 1) =~= seq![]);
  assert(fifo_queue_at(l2, 2) =~= seq![]);
  assert(fifo_queue_at(l2, 3) =~= seq![]);
  assert(fifo_queue_at(l2, 4) =~= seq![]);
  assert(fifo_queue_at(l2, 5) =~= seq![]);
  assert(is_complete_tick_cycle(l2, 0, 5));
  one_more_tick(l, l2, per_tick, 2, 1);
}

#[verifier::rlimit(150)]
proof fn server_worker_grows(tid: TaskId, n: nat, per_tick: nat)
  requires
    n >= 1,
    server_polls_are(tid, (n - 1) as nat),
    executor_inv(server_worker(tid, (n - 1) as nat), per_tick),
  ensures
    server_polls_are(tid, n),
    executor_progress(server_worker(tid, (n - 1) as nat), server_worker(tid, n), per_tick),
{
  let l = server_worker(tid, (n - 1) as nat);
  let l2 = server_worker(tid, n);
  let t = server_tick(tid, n);
  let m = l.len() as int;
  assert(l2 == l + t);
  assert forall |i: int| 0 <= i < m implies l[i] == #[trigger] l2[i] by { }
  assert forall |i: int| m <= i < l2.len() implies #[trigger] l2[i] == t[i - m] by { }
  assert(is_prefix_of(l, l2)) by { assert(l =~= l2.subrange(0, m)); }
  fifo_queue_prefix_preserved(l, l2, m);
  assert(fifo_queue_at(l2, m) =~= seq![]);
  assert(l2[m] == t[0] && l2[m + 1] == t[1] && l2[m + 2] == t[2] && l2[m + 3] == t[3] && l2[m + 4] == t[4]);
  assert forall |i: int| #[trigger] is_poll_task_at(l2, i) implies is_poll_place(n, i) by {
    if i < m { assert(is_poll_task_at(l, i)); } else { assert(l2[i] == t[i - m]); }
  }
  assert(is_complete_tick_cycle(l2, m, l2.len() as int)) by {
    assert(l2[l2.len() - 1] == t[t.len() - 1]);
    assert forall |k: int| m < k < l2.len() - 1 implies
      !#[trigger] is_tick_begin_at(l2, k) && !is_tick_end_at(l2, k) by { assert(l2[k] == t[k - m]); }
  }
  assert(fifo_queue_at(l2, m + 1) =~= seq![]);
  if n == 1 {
    assert(l2[m + 5] == t[5] && l2[m + 6] == t[6]);
    assert(fifo_queue_at(l2, m + 2) =~= seq![tid]);
    assert(fifo_queue_at(l2, m + 3) =~= seq![]);
    assert(fifo_queue_at(l2, m + 4) =~= seq![]);
    assert(fifo_queue_at(l2, m + 5) =~= seq![]);
    assert(fifo_queue_at(l2, m + 6) =~= seq![]);
    assert(fifo_queue_at(l2, m + 7) =~= seq![]);
    server_poll_is_right(tid, l2, 7, 6);
    one_more_tick(l, l2, per_tick, m + 4, m + 3);
  } else if n == 2 {
    let u = second(tid);
    assert(l2[m + 5] == t[5] && l2[m + 6] == t[6] && l2[m + 7] == t[7] && l2[m + 8] == t[8] && l2[m + 9] == t[9]);
    assert(fifo_queue_at(l2, m + 2) =~= seq![u]);
    assert(fifo_queue_at(l2, m + 3) =~= seq![]);
    assert(fifo_queue_at(l2, m + 4) =~= seq![]);
    assert(fifo_queue_at(l2, m + 5) =~= seq![]);
    assert(fifo_queue_at(l2, m + 6) =~= seq![]);
    assert(fifo_queue_at(l2, m + 7) =~= seq![tid]);
    assert(fifo_queue_at(l2, m + 8) =~= seq![]);
    assert(fifo_queue_at(l2, m + 9) =~= seq![]);
    assert(fifo_queue_at(l2, m + 10) =~= seq![]);
    server_poll_is_right(u, l2, 14, 13);
    server_poll_is_right(tid, l2, 19, 6);
    one_more_tick(l, l2, per_tick, m + 4, m + 3);
  } else if n == 3 {
    assert(l2[m + 5] == t[5] && l2[m + 6] == t[6] && l2[m + 7] == t[7]);
    assert(fifo_queue_at(l2, m + 2) =~= seq![]);
    assert(fifo_queue_at(l2, m + 3) =~= seq![]);
    assert(fifo_queue_at(l2, m + 4) =~= seq![]);
    assert(fifo_queue_at(l2, m + 5) =~= seq![tid]);
    assert(fifo_queue_at(l2, m + 6) =~= seq![]);
    assert(fifo_queue_at(l2, m + 7) =~= seq![]);
    assert(fifo_queue_at(l2, m + 8) =~= seq![]);
    server_poll_is_right(tid, l2, 27, 6);
    one_more_tick(l, l2, per_tick, m + 2, m + 1);
  } else {
    assert(fifo_queue_at(l2, m + 2) =~= seq![]);
    assert(fifo_queue_at(l2, m + 3) =~= seq![]);
    assert(fifo_queue_at(l2, m + 4) =~= seq![]);
    assert(fifo_queue_at(l2, m + 5) =~= seq![]);
    one_more_tick(l, l2, per_tick, m + 2, m + 1);
  }
}

proof fn server_worker_rules(tid: TaskId, n: nat, per_tick: nat)
  ensures
    server_polls_are(tid, n),
    executor_inv(server_worker(tid, n), per_tick),
  decreases n,
{
  if n > 0 {
    server_worker_rules(tid, (n - 1) as nat, per_tick);
    server_worker_grows(tid, n, per_tick);
  } else {
    first_tick_is_right(tid, per_tick);
  }
}

#[verifier::rlimit(100)]
proof fn server_tick_counts(tid: TaskId, n: nat)
  ensures
    copied(server_tick(tid, n)) == server_queue(tid, 6).subrange(if n < 1 || n > 3 { 6 } else { server_seen((n - 1) as nat) }, if n < 1 { 6 } else { server_seen(n) }),
    n_taken(server_tick(tid, n)) == if n == 1 || n == 3 { 1nat } else if n == 2 { 2 } else { 0 },
    count_polls_for_tid(server_tick(tid, n), tid) == if 1 <= n <= 3 { 1nat } else { 0 },
{
  let t = server_tick(tid, n);
  counts_step(t, tid, 0);
  counts_step(t, tid, 1);
  counts_step(t, tid, 2);
  counts_step(t, tid, 3);
  counts_step(t, tid, 4);
  if t.len() >= 6 { counts_step(t, tid, 5); }
  if t.len() >= 7 { counts_step(t, tid, 6); }
  if t.len() >= 8 { counts_step(t, tid, 7); }
  if t.len() >= 9 { counts_step(t, tid, 8); counts_step(t, tid, 9); }
  assert(t.take(0) =~= seq![]);
  assert(t.take(t.len() as int) =~= t);
  let (a, b) = (if n < 1 || n > 3 { 6 } else { server_seen((n - 1) as nat) }, if n < 1 { 6 } else { server_seen(n) });
  assert(copied(t) =~= server_queue(tid, 6).subrange(a, b));
}

spec fn server_taken(n: nat) -> nat { if n < 1 { 0 } else if n < 2 { 1 } else if n < 3 { 3 } else { 4 } }

spec fn server_polls(n: nat) -> nat { if n < 3 { n } else { 3 } }

proof fn server_counts(tid: TaskId, n: nat)
  ensures
    copied(server_worker(tid, n)) == server_queue(tid, server_seen(n)),
    n_taken(server_worker(tid, n)) == server_taken(n),
    count_polls_for_tid(server_worker(tid, n), tid) == server_polls(n),
  decreases n,
{
  server_tick_counts(tid, n);
  if n > 0 {
    let before = (n - 1) as nat;
    server_counts(tid, before);
    copied_of_both(server_worker(tid, before), server_tick(tid, n));
    polls_of_both(server_worker(tid, before), server_tick(tid, n), tid);
  }
  assert(copied(server_worker(tid, n)) =~= server_queue(tid, server_seen(n)));
}

// === The reactor's log keeps to the rules of the reactor ===

/// The first k events are the busy ones. After that come only quiet rounds.
pub open spec fn busy_first(l: rl::Log, k: int) -> bool {
  &&& k == 11 || k == 16 || k == 29 || k == 37 || k == 39 || k == 48
  &&& l.len() >= k
  &&& k < 48 ==> l.len() == k
  &&& forall |i: int| 0 <= i < k ==> #[trigger] l[i] == server_event(i)
  &&& forall |i: int| k <= i < l.len() ==> quiet(#[trigger] l[i])
}

pub open spec fn quiet(e: re::ReactorEvent) -> bool {
  e == round_begins() || e == round_ends() || e == clock_shows(1) || e == no_events()
}

/// Where rid was opened.
pub open spec fn opened_at(rid: ResourceIdView) -> int { if rid == 5 { 1 } else if rid == 6 { 12 } else { 25 } }

/// The latest waker before the socket got ready at i.
pub open spec fn waker_before(i: int) -> int { if i == 8 { 4 } else if i == 21 { 15 } else if i == 34 { 17 } else { 38 } }

/// Which event is where.
#[verifier::rlimit(100)]
pub proof fn server_does(l: rl::Log, k: int, i: int)
  requires
    busy_first(l, k),
  ensures
    rl::io_syscall_register_at(l, i) <==> i < k && (i == 1 || i == 12 || i == 25),
    rl::io_syscall_registered_at(l, i) <==> i < k && (i == 1 || i == 12 || i == 25),
    rl::io_syscall_registered_at(l, i) ==> opened_at(re::get_io_syscall_register_rid(l[i])) == i
      && 5 <= re::get_io_syscall_register_rid(l[i]) <= 7,
    rl::is_inbound_register_io_begin_at(l, i) <==> i < k && (i == 0 || i == 11 || i == 24),
    rl::is_inbound_register_io_end_at(l, i) <==> i < k && (i == 2 || i == 13 || i == 26),
    rl::is_succ_set_waker_at(l, i) <==> i < k && (i == 4 || i == 15 || i == 17 || i == 28 || i == 30 || i == 38),
    rl::is_succ_set_waker_at(l, i) ==> re::get_set_waker_rid(l[i]) == (if i == 30 { 7nat } else if i == 17 || i == 38 { 6 } else { 5 })
      && re::get_set_waker_interest(l[i]) == (true, false),
    !rl::is_succ_register_timer_at(l, i),
    !rl::is_succ_deregister_timer_at(l, i),
    rl::is_io_event_ready_at(l, i) <==> i < k && (i == 8 || i == 21 || i == 34 || i == 42),
    rl::is_io_event_ready_at(l, i) ==> re::get_io_event(l[i])
      == (IoEventView { resource_id: if i < 30 { 5 } else { 6 }, readable: true, writable: false }),
    rl::is_wake_task_at(l, i) <==> i < k && (i == 9 || i == 22 || i == 35 || i == 43),
    rl::io_syscall_deregistered_at(l, i) <==> i < k && i == 46,
    rl::is_inbound_deregister_io_begin_at(l, i) <==> i < k && i == 45,
    rl::is_inbound_deregister_io_end_at(l, i) <==> i < k && i == 47,
{
  if 0 <= i < k {
    assert(l[i] == server_event(i));
  } else if k <= i < l.len() {
    assert(quiet(l[i]));
  }
}

/// All of these at once, for proofs about every place in the log.
spec fn server_facts(l: rl::Log, k: int) -> bool {
  &&& busy_first(l, k)
  &&& forall |i: int| #[trigger] rl::io_syscall_registered_at(l, i) <==> i < k && (i == 1 || i == 12 || i == 25)
  &&& forall |i: int| #[trigger] rl::is_succ_set_waker_at(l, i)
        <==> i < k && (i == 4 || i == 15 || i == 17 || i == 28 || i == 30 || i == 38)
  &&& forall |i: int| #[trigger] rl::io_syscall_deregistered_at(l, i) <==> i < k && i == 46
  &&& forall |i: int| !#[trigger] rl::is_succ_register_timer_at(l, i)
}

proof fn server_all_facts(l: rl::Log, k: int)
  requires
    busy_first(l, k),
  ensures
    server_facts(l, k),
{
  assert forall |i: int| #[trigger] rl::io_syscall_registered_at(l, i) <==> i < k && (i == 1 || i == 12 || i == 25) by {
    server_does(l, k, i);
  }
  assert forall |i: int| #[trigger] rl::is_succ_set_waker_at(l, i)
    <==> i < k && (i == 4 || i == 15 || i == 17 || i == 28 || i == 30 || i == 38) by { server_does(l, k, i); }
  assert forall |i: int| #[trigger] rl::io_syscall_deregistered_at(l, i) <==> i < k && i == 46 by { server_does(l, k, i); }
  assert forall |i: int| !#[trigger] rl::is_succ_register_timer_at(l, i) by { server_does(l, k, i); }
}

/// No number is used twice, so the latest registration of rid is the only one.
proof fn opened_once(l: rl::Log, k: int, rid: ResourceIdView, before: int)
  requires
    busy_first(l, k),
    5 <= rid <= 7,
    opened_at(rid) < before <= l.len(),
    opened_at(rid) < k,
  ensures
    rl::find_io_syscall_register_for_rid(l, rid, before) == opened_at(rid),
  decreases before,
{
  server_does(l, k, before - 1);
  if before - 1 > opened_at(rid) {
    opened_once(l, k, rid, before - 1);
  } else {
    assert(l[before - 1] == server_event(before - 1));
  }
}

proof fn waker_is_for_an_open_socket(l: rl::Log, k: int, sw: int)
  requires
    busy_first(l, k),
    rl::is_succ_set_waker_at(l, sw),
  ensures
    rl::io_syscall_active_at_set_waker(l, re::get_set_waker_rid(l[sw]), sw),
{
  server_all_facts(l, k);
  server_does(l, k, sw);
  let rid = re::get_set_waker_rid(l[sw]);
  opened_once(l, k, rid, sw);
  assert(l[opened_at(rid)] == server_event(opened_at(rid)));
}

#[verifier::rlimit(100)]
proof fn server_opens_and_drops(l: rl::Log, k: int)
  requires
    busy_first(l, k),
  ensures
    action_safety_satisfied(timer_deadline_future::timer_deadline_future(), l),
    action_safety_satisfied(timer_reg_uniqueness::timer_reg_uniqueness(), l),
    action_safety_satisfied(timer_io_disjoint::timer_io_disjoint_at_timer(), l),
    action_safety_satisfied(timer_io_disjoint::timer_io_disjoint_at_io(), l),
    action_safety_satisfied(timer_waker_validity::timer_waker_validity(), l),
    local_liveness_satisfied(wake_on_expired::wake_on_expired(), l),
    action_safety_satisfied(io_reg_uniqueness::io_reg_uniqueness(), l),
    action_safety_satisfied(register_io_in_cycle::register_io_in_cycle(), l),
    action_safety_satisfied(deregister_io_in_cycle::deregister_io_in_cycle(), l),
    action_safety_satisfied(inbound_register_io_result::inbound_register_io_result(), l),
    action_safety_satisfied(inbound_deregister_io_result::inbound_deregister_io_result(), l),
    action_safety_satisfied(set_waker_active_io::set_waker_active_io(), l),
{
  server_all_facts(l, k);
  let disjoint_io = timer_io_disjoint::timer_io_disjoint_at_io();
  assert forall |i: int| #[trigger] (disjoint_io.acceptance)(l, i) implies (disjoint_io.validity)(l, i) by {
    timer_io_disjoint::intro_no_timer_with_rid_before(l, re::get_io_syscall_register_rid(l[i]), i);
  }
  let unique = io_reg_uniqueness::io_reg_uniqueness();
  assert forall |i: int| #[trigger] (unique.acceptance)(l, i) implies (unique.validity)(l, i) by {
    server_does(l, k, i);
    let rid = re::get_io_syscall_register_rid(l[i]);
    assert forall |j: int| 0 <= j < i && rl::io_syscall_registered_at(l, j) implies
      re::get_io_syscall_register_rid(l[j]) != rid by { server_does(l, k, j); }
    io_reg_uniqueness::intro_no_prior_io_syscall_registration(l, rid, i);
  }
  let reg = register_io_in_cycle::register_io_in_cycle();
  assert forall |i: int| #[trigger] (reg.acceptance)(l, i) implies (reg.validity)(l, i) by {
    server_does(l, k, i);
    server_does(l, k, i - 1);
    assert(register_io_in_cycle::find_last_inbound_register_io_begin(l, i) == i - 1);
  }
  let dereg = deregister_io_in_cycle::deregister_io_in_cycle();
  assert forall |i: int| #[trigger] (dereg.acceptance)(l, i) implies (dereg.validity)(l, i) by {
    server_does(l, k, i);
    server_does(l, k, 45);
    assert(deregister_io_in_cycle::find_last_inbound_deregister_io_begin(l, 46) == 45);
  }
  let reg_result = inbound_register_io_result::inbound_register_io_result();
  assert forall |i: int| #[trigger] (reg_result.acceptance)(l, i) implies (reg_result.validity)(l, i) by {
    server_does(l, k, i);
    server_does(l, k, i - 1);
    server_does(l, k, i - 2);
    reveal_with_fuel(inbound_register_io_result::find_register_io_cycle_begin, 3);
    assert(inbound_register_io_result::find_register_io_cycle_begin(l, i) == i - 2);
    assert(l[i] == server_event(i) && l[i - 1] == server_event(i - 1) && l[i - 2] == server_event(i - 2));
    assert(rl::io_syscall_register_at(l, i - 1) && l[i - 1] == l[i - 1]);
  }
  let dereg_result = inbound_deregister_io_result::inbound_deregister_io_result();
  assert forall |i: int| #[trigger] (dereg_result.acceptance)(l, i) implies (dereg_result.validity)(l, i) by {
    server_does(l, k, i);
    server_does(l, k, 46);
    server_does(l, k, 45);
    reveal_with_fuel(inbound_deregister_io_result::find_deregister_io_cycle_begin, 3);
    assert(inbound_deregister_io_result::find_deregister_io_cycle_begin(l, 47) == 45);
    assert(l[45] == server_event(45) && l[46] == server_event(46) && l[47] == server_event(47));
    assert(rl::io_syscall_deregistered_at(l, 46) && l[46] == l[46]);
  }
  let set = set_waker_active_io::set_waker_active_io();
  assert forall |i: int| #[trigger] (set.acceptance)(l, i) implies (set.validity)(l, i) by { waker_is_for_an_open_socket(l, k, i); }
}

/// Between the latest waker for a socket and the moment when it gets ready, nobody sets another one for it.
proof fn server_latest_waker(l: rl::Log, k: int, ready: int, before: int)
  requires
    busy_first(l, k),
    ready < k && (ready == 8 || ready == 21 || ready == 34 || ready == 42),
    waker_before(ready) < before <= ready,
  ensures
    wake_on_io_ready::find_last_set_waker_for_rid_readable_rec(l, re::get_io_event(l[ready]).resource_id, before)
      == waker_before(ready),
  decreases before,
{
  server_does(l, k, ready);
  server_does(l, k, before - 1);
  if before - 1 > waker_before(ready) { server_latest_waker(l, k, ready, before - 1); }
}

#[verifier::rlimit(100)]
proof fn server_wakes(l: rl::Log, k: int)
  requires
    busy_first(l, k),
  ensures
    action_safety_satisfied(io_ready_in_park::io_ready_in_park(), l),
    action_safety_satisfied(io_waker_validity::io_waker_validity(), l),
    action_safety_satisfied(wake_has_registration::wake_has_registration(), l),
    local_liveness_satisfied(wake_on_io_ready::wake_on_io_ready_readable(), l),
    local_liveness_satisfied(wake_on_io_ready::wake_on_io_ready_writable(), l),
{
  let ready = io_ready_in_park::io_ready_in_park();
  assert forall |i: int| #[trigger] (ready.acceptance)(l, i) implies (ready.validity)(l, i) by {
    server_does(l, k, i);
    assert(l[i - 3] == server_event(i - 3) && l[i - 2] == server_event(i - 2) && l[i - 1] == server_event(i - 1));
    in_round_from(l, i - 3, i);
  }
  let waker = io_waker_validity::io_waker_validity();
  assert forall |i: int| #[trigger] (waker.acceptance)(l, i) implies (waker.validity)(l, i) by {
    server_does(l, k, i);
    let sw = waker_before(i - 1);
    server_does(l, k, sw);
    assert(l[i] == server_event(i) && l[sw] == server_event(sw));
    waker_is_for_an_open_socket(l, k, sw);
  }
  let known = wake_has_registration::wake_has_registration();
  assert forall |i: int| #[trigger] (known.acceptance)(l, i) implies (known.validity)(l, i) by {
    server_does(l, k, i);
    assert(l[i] == server_event(i));
    let j = opened_at(re::get_wake_task_source_rid(l[i]));
    server_does(l, k, j);
    assert(l[j] == server_event(j));
  }
  let read = wake_on_io_ready::wake_on_io_ready_readable();
  assert forall |i: int| #[trigger] (read.acceptance)(l, i) implies
    exists |j: int| #![trigger (read.fulfillment)(l, i, j)]
      j > i && (read.fulfillment)(l, i, j) && (read.timely)(l, i, j) by {
    server_does(l, k, i);
    server_does(l, k, i + 1);
    let sw = waker_before(i);
    server_latest_waker(l, k, i, i);
    assert(l[i] == server_event(i) && l[i + 1] == server_event(i + 1) && l[sw] == server_event(sw));
    assert((read.fulfillment)(l, i, i + 1));
  }
  let write = wake_on_io_ready::wake_on_io_ready_writable();
  assert forall |i: int| #[trigger] (write.acceptance)(l, i) implies
    exists |j: int| #![trigger (write.fulfillment)(l, i, j)]
      j > i && (write.fulfillment)(l, i, j) && (write.timely)(l, i, j) by { server_does(l, k, i); }
}

pub open spec fn server_rounds_ok(n: nat) -> bool {
  let l = server_reactor(n);
  busy_first(l, busy_until(n)) && park_rules(l) && reactor_inv(l)
}

/// From l to l2 the reactor did one round, from start to end.
#[verifier::rlimit(100)]
pub proof fn one_more_server_round(l: rl::Log, l2: rl::Log, k: int, start: int, end: int)
  requires
    busy_first(l2, k),
    park_rules(l),
    rl::is_prefix_of(l, l2) && l.len() < l2.len(),
    l.len() <= start && end < l2.len() && end == start + (if k == 48 && start >= 48 { 3int } else { 5 }),
    l2[start] == round_begins() && l2[end] == round_ends(),
    re::is_get_current_time(l2[start + 1]) && re::is_poll_events(l2[start + 2]),
    forall |i: int| start + 2 < i < end ==> re::is_io_event_ready(#[trigger] l2[i]) || re::is_wake_task(l2[i]),
    forall |i: int| l.len() <= i < start || end < i < l2.len() ==> may_be_outside_a_park(#[trigger] l2[i]),
  ensures
    park_rules(l2) && reactor_inv(l2),
    reactor_progress(l, l2),
{
  one_more_round(l, l2, start, end);
  server_opens_and_drops(l2, k);
  server_wakes(l2, k);
}

#[verifier::rlimit(150)]
pub proof fn server_rounds_grow(n: nat)
  requires
    n >= 1,
    server_rounds_ok((n - 1) as nat),
  ensures
    server_rounds_ok(n),
    reactor_progress(server_reactor((n - 1) as nat), server_reactor(n)),
{
  let l = server_reactor((n - 1) as nat);
  let l2 = server_reactor(n);
  let m = l.len() as int;
  if n > 3 { assert(l2 == l + quiet_round()); }
  assert forall |i: int| 0 <= i < m implies l[i] == #[trigger] l2[i] by {
    if n <= 3 { assert(l[i] == server_event(i)); }
  }
  assert(rl::is_prefix_of(l, l2)) by { assert(l =~= l2.subrange(0, m)); }
  assert(busy_first(l2, busy_until(n))) by {
    assert forall |i: int| busy_until(n) <= i < l2.len() implies quiet(#[trigger] l2[i]) by {
      if i < m { assert(quiet(l[i])); } else { assert(l2[i] == quiet_round()[i - m]); }
    }
  }
  if n > 3 {
    let q = quiet_round();
    assert(l2[m] == q[0] && l2[m + 1] == q[1] && l2[m + 2] == q[2] && l2[m + 3] == q[3]);
    one_more_server_round(l, l2, 48, m, m + 3);
  } else {
    let start: int = if n == 1 { 18 } else if n == 2 { 31 } else { 39 };
    one_more_server_round(l, l2, busy_until(n), start, start + 5);
  }
}

pub proof fn server_rounds_rules(n: nat)
  ensures
    server_rounds_ok(n),
  decreases n,
{
  if n > 0 {
    server_rounds_rules((n - 1) as nat);
    server_rounds_grow(n);
  } else {
    let empty: rl::Log = seq![];
    let l = server_reactor(0);
    assert(rl::is_prefix_of(empty, l)) by { assert(empty =~= l.subrange(0, 0)); }
    one_more_server_round(empty, l, 16, 5, 10);
  }
}

// === The task's log ===

#[verifier::rlimit(60)]
pub proof fn handler_does(n: nat, i: int)
  ensures
    handler_log(n).len() == handler_len(n),
    0 <= i < handler_len(n) ==> ({
      let e = handler_log(n)[i];
      &&& e == handler_polls()[i]
      &&& is_reactor_operation(e) <==> i == 1 || i == 4 || i == 7
      &&& ue::is_succ_set_waker(e) <==> i == 1 || i == 4
      &&& i == 1 || i == 4 ==> e == reads(6)
      &&& ue::is_deregister_io(e) <==> i == 7
      &&& !ue::is_register_io(e) && !ue::is_register_timer(e) && !ue::is_pass_waker(e) && !ue::is_defer(e)
      &&& ue::is_poll_begin(e) <==> i == 0 || i == 3 || i == 6
      &&& ue::is_poll_end_pending(e) <==> i == 2 || i == 5
    }),
{
}

#[verifier::rlimit(60)]
pub proof fn handler_waits(n: nat)
  ensures
    ({
      let l = handler_log(n);
      let last = l.len() - 1;
      &&& utilities_inv(l)
      &&& n < 3 ==> ul::waits_for_socket(l, last - 1, true, last)
      &&& n < 3 ==> forall |t: int, reading: bool| #[trigger] ul::waits_for_socket(l, t, reading, last) ==> t == last - 1 && reading
      &&& forall |t: int| !#[trigger] ul::waits_for_timer(l, t, last)
      &&& !ul::has_defer_in_current_poll(l, last)
    }),
{
  let l = handler_log(n);
  let last = l.len() - 1;
  handler_does(n, 0);
  assert forall |i: int| 0 <= i < l.len() implies (ue::is_poll_begin(#[trigger] l[i]) <==> i == 0 || i == 3 || i == 6) by {
    handler_does(n, i);
  }
  reveal_with_fuel(ul::find_last_poll_begin, 4);
  let wake = wakeup_guarantee();
  assert forall |i: int| #[trigger] (wake.acceptance)(l, i) implies (wake.validity)(l, i) by {
    handler_does(n, i);
    handler_does(n, i - 1);
    assert(ul::waits_for_socket(l, i - 1, true, i));
  }
  if n < 3 {
    handler_does(n, last);
    handler_does(n, last - 1);
    assert(ul::waits_for_socket(l, last - 1, true, last));
  }
  assert forall |t: int, reading: bool| #[trigger] ul::waits_for_socket(l, t, reading, last) && n < 3 implies
    t == last - 1 && reading by { handler_does(n, t); }
  assert forall |t: int| !#[trigger] ul::waits_for_timer(l, t, last) by { handler_does(n, t); }
  if ul::has_defer_in_current_poll(l, last) {
    let j = choose |j: int| #![trigger l[j]] ul::in_current_poll_cycle(l, j, last) && ue::is_defer(l[j]);
    handler_does(n, j);
  }
}

proof fn server_last_poll(tid: TaskId, n: nat)
  ensures
    n == 0 ==> !has_poll_for_id(server_worker(tid, n), tid),
    1 <= n < 3 ==> last_poll_is_pending(server_worker(tid, n), tid),
    n >= 3 ==> !last_poll_is_pending(server_worker(tid, n), tid) && task_polled_to_ready(server_worker(tid, n), tid),
{
  let l = server_worker(tid, n);
  server_worker_rules(tid, n, 1);
  if n >= 1 {
    let p = if n < 2 { 7int } else if n < 3 { 19 } else { 27 };
    assert(is_poll_task_for_id_at(l, p, tid) && l[p] == l[p]);
    assert(has_poll_for_id(l, tid));
    last_poll_idx_properties(l, tid);
    let last = last_poll_idx_for_id(l, tid);
    assert(is_poll_task_at(l, last));
    assert(last == p) by { if last < p { assert(!is_poll_task_for_id_at(l, p, tid)); } }
    if n >= 3 { assert(is_poll_ready_for_id_at(l, p, tid) && l[p] == l[p]); }
  } else if has_poll_for_id(l, tid) {
    let i = choose |i: int| #![trigger l[i]] 0 <= i < l.len() && is_poll_task_for_id_at(l, i, tid);
    assert(is_poll_task_at(l, i));
  }
}

// === Each state of the run ===

#[verifier::rlimit(60)]
proof fn server_waiting(tid: TaskId, n: nat)
  ensures
    waiting(server_logs(tid, n)) == if n == 0 { seq![tid] } else if n == 1 { seq![second(tid)] } else { seq![] },
{
  let u = second(tid);
  let q = |k: int| server_queue(tid, k);
  assert(q(0) =~= seq![]);
  assert(q(1).drop_last() =~= q(0) && q(2).drop_last() =~= q(1) && q(3).drop_last() =~= q(2));
  assert(q(4).drop_last() =~= q(3) && q(5).drop_last() =~= q(4) && q(6).drop_last() =~= q(5));
  assert(joined_ids(q(1)) =~= seq![tid]) by { reveal_with_fuel(joined_ids, 2); }
  assert(joined_ids(q(2)) =~= seq![tid, u]);
  assert(joined_ids(q(3)) =~= seq![tid, u]);
  assert(joined_ids(q(4)) =~= seq![tid, u, tid]);
  assert(joined_ids(q(5)) =~= seq![tid, u, tid]);
  assert(joined_ids(q(6)) =~= seq![tid, u, tid, tid]);
  server_counts(tid, n);
  assert(waiting(server_logs(tid, n)) =~= if n == 0 { seq![tid] } else if n == 1 { seq![u] } else { seq![] });
}

proof fn server_owns(tid: TaskId, limits: Limits, n: nat)
  ensures
    owns(server_after(tid, limits, n), 1, tid),
    wakes_go_to_owner(server_after(tid, limits, n), 1),
{
  let s = server_after(tid, limits, n);
  assert(s.workers[1] == server_logs(tid, n));
  let q = s.workers[1].queue;
  assert(q[0] == joined(tid, How::Spawned));
  if n >= 1 { assert(q[1] == joined(second(tid), How::Spawned)); }
}

#[verifier::rlimit(60)]
proof fn handler_fits(tid: TaskId, limits: Limits, n: nat)
  ensures
    task_logs_fit(server_after(tid, limits, n), 1, tid),
{
  let s = server_after(tid, limits, n).view(1);
  assert(server_after(tid, limits, n).workers[1] == server_logs(tid, n));
  server_last_poll(tid, n);
  if n >= 1 {
    let t = s.task_logs[tid];
    assert(t == handler_log(n));
    server_rounds_rules(n);
    handler_waits(n);
    handler_does(n, handler_len(n) - 1);
    assert forall |i: int| 0 <= i < t.len() && is_reactor_operation(#[trigger] t[i]) implies {
      &&& s.events.contains_key((tid, i))
      &&& 0 <= s.events[(tid, i)] < s.reactor_log.len()
      &&& is_event_of(s.reactor_log[s.events[(tid, i)]], t[i])
    } by {
      handler_does(n, i);
      let r = s.events[(tid, i)];
      assert(r == if i == 1 { 17int } else if i == 4 { 38 } else { 46 });
      assert(s.reactor_log[r] == server_event(r));
    }
  }
}

/// Others set wakers for other sockets meanwhile, and the reactor called none for tid yet.
#[verifier::rlimit(100)]
pub proof fn handler_is_left_alone(tid: TaskId, limits: Limits, n: nat)
  requires
    1 <= n < 3,
  ensures
    ({
      let (l, r) = (server_reactor(n), if n == 1 { 17int } else { 38 });
      &&& waker_stays(l, r, true) && !socket_waker_called(l, r)
      &&& count_poll_events_in_range(l, r, l.len() as int) <= 1
      &&& server_events(tid, n)[(tid, handler_len(n) - 2)] == r
    }),
{
  let (l, r) = (server_reactor(n), if n == 1 { 17int } else { 38 });
  let k = busy_until(n);
  server_rounds_rules(n);
  server_does(l, k, r);
  assert forall |j: int| #![trigger l[j]] r < j < l.len() implies
    !(rl::io_syscall_deregistered_at(l, j) && re::get_io_syscall_deregister_rid(l[j]) == re::get_set_waker_rid(l[r]))
      && !(rl::is_succ_set_waker_at(l, j) && re::get_set_waker_rid(l[j]) == re::get_set_waker_rid(l[r]) && is_for(l[j], true))
      && !(rl::is_wake_task_at(l, j) && re::get_wake_task_source_rid(l[j]) == re::get_set_waker_rid(l[r])) by {
    server_does(l, k, j);
    assert(l[j] == server_event(j));
  }
  if n == 1 {
    assert(forall |j: int| 17 <= j < 29 ==> #[trigger] l[j] == server_event(j));
    assert(l[17] == server_event(17) && l[18] == server_event(18) && l[19] == server_event(19));
    few_polls(l, 21);
    reveal_with_fuel(count_poll_events_in_range, 5);
  } else {
    assert(l[38] == server_event(38));
    reveal_with_fuel(count_poll_events_in_range, 2);
  }
}

proof fn few_polls(l: rl::Log, start: int)
  requires
    busy_first(l, 29),
    21 <= start <= 29,
  ensures
    count_poll_events_in_range(l, start, 29) == 0,
  decreases 29 - start,
{
  if start < 29 {
    assert(l[start] == server_event(start));
    few_polls(l, start + 1);
  }
}

#[verifier::rlimit(60)]
proof fn server_state_is_ok(tid: TaskId, limits: Limits, n: nat)
  requires
    enough_for_the_server(limits),
  ensures
    runtime_ok(server_after(tid, limits, n), 1),
    task_logs_fit(server_after(tid, limits, n), 1, tid),
    environment_ok(server_after(tid, limits, n), 1, tid),
{
  let s = server_after(tid, limits, n);
  let v = s.view(1);
  let l = s.workers[1];
  assert(l == server_logs(tid, n));
  server_owns(tid, limits, n);
  server_waiting(tid, n);
  server_counts(tid, n);
  server_worker_rules(tid, n, limits.per_tick);
  server_rounds_rules(n);
  handler_fits(tid, limits, n);
  server_last_poll(tid, n);
  handler_waits(n);
  assert(copy_is_right(l)) by { assert(copied(l.worker) =~= l.queue.subrange(0, server_seen(n))); }
  if 1 <= n < 3 { handler_is_left_alone(tid, limits, n); }
  assert(woken_task_joins_in_time(s, 1, tid)) by {
    assert forall |i: int| !#[trigger] on_its_way_since(l.queue, i, tid) by {
      if on_its_way_since(l.queue, i, tid) {
        assert(i == 2 || i == 4);
        assert(joins_woken_at(l.queue, i + 1, tid));
      }
    }
  }
}

// === Each step ===

#[verifier::rlimit(60)]
proof fn handler_logs_grow(tid: TaskId, limits: Limits, n: nat)
  requires
    n >= 1,
  ensures
    ({
      let (s, s2) = (server_after(tid, limits, (n - 1) as nat).view(1), server_after(tid, limits, n).view(1));
      new_operations_have_new_events(s, s2, tid) && grows_when_polled(s, s2, tid)
    }),
{
  let before = (n - 1) as nat;
  let (a, b) = (server_after(tid, limits, before), server_after(tid, limits, n));
  assert(a.workers[1] == server_logs(tid, before) && b.workers[1] == server_logs(tid, n));
  let t = b.workers[1].tasks[tid];
  assert(t == handler_log(n));
  server_rounds_rules(before);
  server_worker_rules(tid, before, 1);
  server_worker_rules(tid, n, 1);
  handler_does(n, 0);
  handler_does(before, 0);
  assert forall |i: int| 0 <= i < t.len() && is_reactor_operation(#[trigger] t[i]) implies
    (i == 1 || i == 4 || i == 7)
      && b.workers[1].events[(tid, i)] == (if i == 1 { 17int } else if i == 4 { 38 } else { 46 }) by { handler_does(n, i); }
  let l2 = b.workers[1].worker;
  if has_poll_task_for_id_after(l2, tid, a.workers[1].worker.len() as int) {
    let i = choose |i: int| #![trigger l2[i]] a.workers[1].worker.len() <= i < l2.len() && is_poll_task_for_id_at(l2, i, tid);
    assert(is_poll_task_at(l2, i));
  }
  if n == 1 { assert(is_poll_task_for_id_at(l2, 7, tid) && l2[7] == l2[7]); }
  if n == 2 { assert(is_poll_task_for_id_at(l2, 19, tid) && l2[19] == l2[19]); }
  if n == 3 { assert(is_poll_task_for_id_at(l2, 27, tid) && l2[27] == l2[27]); }
}

#[verifier::rlimit(100)]
proof fn one_server_step(tid: TaskId, limits: Limits, n: nat)
  requires
    n >= 1,
    enough_for_the_server(limits),
  ensures
    one_tick_of(server_after(tid, limits, (n - 1) as nat), server_after(tid, limits, n), 1, tid),
{
  let before = (n - 1) as nat;
  let (s, s2) = (server_after(tid, limits, before), server_after(tid, limits, n));
  let (l, l2) = (s.workers[1], s2.workers[1]);
  assert(l == server_logs(tid, before) && l2 == server_logs(tid, n));
  server_state_is_ok(tid, limits, n);
  server_worker_rules(tid, before, limits.per_tick);
  server_worker_grows(tid, n, limits.per_tick);
  server_counts(tid, n);
  server_rounds_rules(before);
  server_rounds_grow(n);
  handler_logs_grow(tid, limits, n);
  assert(l.queue.is_prefix_of(l2.queue)) by { assert(l.queue =~= l2.queue.subrange(0, l.queue.len() as int)); }
  assert(l.queue.is_prefix_of(copied(l2.worker))) by {
    assert(l.queue =~= copied(l2.worker).subrange(0, l.queue.len() as int));
  }
  assert(task_logs_grow(l.tasks, l2.tasks)) by { handler_does(n, 0); handler_does(before, 0); }
  assert(logs_grow(s, s2)) by {
    assert forall |v: Wid| 0 <= v < s.workers.len() implies worker_logs_grow(s.workers[v], #[trigger] s2.workers[v]) by {
      if v == 0 { assert(s.workers[0] == s2.workers[0]); }
    }
  }
  assert(called_wakers_wake(s, s2, 1, tid)) by {
    server_last_poll(tid, before);
    handler_waits(before);
    if 1 <= before < 3 { handler_is_left_alone(tid, limits, before); }
  }
}

// === The run ===

proof fn the_server_starts(tid: TaskId, limits: Limits)
  requires
    enough_for_the_server(limits),
  ensures
    theorem_applies(server_after(tid, limits, 0), 1, tid, 0),
{
  let s = server_after(tid, limits, 0);
  assert(s.workers[1] == server_logs(tid, 0));
  server_state_is_ok(tid, limits, 0);
  server_owns(tid, limits, 0);
  server_waiting(tid, 0);
  server_worker_rules(tid, 0, 1);
  let l = s.workers[1].worker;
  assert forall |i: int| !#[trigger] is_poll_task_at(l, i) by { }
}

pub proof fn the_server_runs(tid: TaskId, limits: Limits, n: nat)
  requires
    enough_for_the_server(limits),
  ensures
    runs(server_after(tid, limits, 0), server_after(tid, limits, n), 1, tid, n),
  decreases n,
{
  let start = server_after(tid, limits, 0);
  let step = |a: RuntimeState, b: RuntimeState| one_tick_of(a, b, 1, tid);
  let env = |a: RuntimeState, t: TaskId| environment_ok(a, 1, t);
  if n == 0 {
    server_state_is_ok(tid, limits, 0);
    env_progress_n_zero(step, start, env, tid);
  } else {
    let before = (n - 1) as nat;
    the_server_runs(tid, limits, before);
    one_server_step(tid, limits, n);
    server_state_is_ok(tid, limits, n);
    env_progress_n_step(step, start, server_after(tid, limits, before), server_after(tid, limits, n), before, env, tid);
  }
}

/// All that the theorem assumes holds in this run. The task is finished at its end. It never opened the connection that it
/// used, it waited for it twice, and a second task still waits for another client.
pub proof fn the_assumptions_can_hold_for_a_server(tid: TaskId, limits: Limits)
  requires
    enough_for_the_server(limits),
  ensures
    ({
      let start = server_after(tid, limits, 0);
      let n = ticks_to_finish(limits, 0);
      let end = server_after(tid, limits, n);
      let polls = end.workers[1].tasks[tid];
      &&& theorem_applies(start, 1, tid, 0)
      &&& runs(start, end, 1, tid, n)
      &&& task_polled_to_ready(end.workers[1].worker, tid)
      &&& forall |i: int| 0 <= i < polls.len() ==> !ue::is_register_io(#[trigger] polls[i])
      &&& polls.len() == 9 && polls[1] == reads(6) && polls[4] == reads(6)
      &&& end.workers[1].tasks[second(tid)] == second_polls()
    }),
{
  let n = ticks_to_finish(limits, 0);
  the_server_starts(tid, limits);
  the_server_runs(tid, limits, n);
  assert(n >= 3) by {
    assert(limits.max_polls * ticks_between_polls(limits) >= 3 * 4) by (nonlinear_arith)
      requires limits.max_polls >= 3, ticks_between_polls(limits) >= 4;
  }
  server_last_poll(tid, n);
  let s = server_after(tid, limits, n);
  assert(s.workers[1] == server_logs(tid, n));
  let polls = s.workers[1].tasks[tid];
  assert(polls == handler_log(n));
  handler_does(n, 1);
  handler_does(n, 4);
  assert forall |i: int| 0 <= i < polls.len() implies !ue::is_register_io(#[trigger] polls[i]) by { handler_does(n, i); }
}

}
