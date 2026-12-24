use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use crate::composed::proof::example_run::*;
#[cfg(verus_keep_ghost)]
use crate::composed::proof::example_run_of_a_server::*;
#[cfg(verus_keep_ghost)]
use crate::composed::proof::example_run_with_a_socket::quiet_round;
#[cfg(verus_keep_ghost)]
use crate::composed::spec::{state::is_task_log_prefix, alignment::*, wakes::{socket_waker_called, waits_only_for_task_wake}};
#[cfg(verus_keep_ghost)]
use crate::framework::module_spec::*;
#[cfg(verus_keep_ghost)]
use crate::reactor::{invariants::*, reactor_progress};
use crate::reactor::spec::{events as re, log as rl};
#[cfg(verus_keep_ghost)]
use crate::stealing::spec::{assumptions::*, rules::*, theorem::*};
use crate::stealing::spec::{events::*, state::*};
#[cfg(verus_keep_ghost)]
use crate::utilities::invariants::wakeup_guarantee::*;
use crate::utilities::spec::{events as ue, log as ul};

// A run with a steal that keeps to everything that the theorem assumes. So the assumptions do not contradict each other: a
// server, in which one worker accepts, and the other one steals the task of a connection. The socket stays with the worker that
// accepted.
//
// The future of `block_on` on worker 0 has opened the listener. It has accepted connection 6 and spawned task tid for it.
// Worker 1 has nothing to do. The states from there on:
//   1. Worker 1 has taken tid out of the queue of worker 0. tid is in no queue.
//   2. Worker 1 has put it into its own queue and polled it. tid waits until it can read connection 6, and asks the reactor of
//      worker 0 for that. Worker 0 has accepted connection 7 and spawned a second task.
//   3. Worker 0 has polled the second task, which waits for its client. Then connection 6 got data, and the reactor of
//      worker 0 called the waker of tid.
//   4. So tid went into the queue of worker 1, which polled it last. Worker 1 has polled it again. tid waits for more.
//   5. More came. Worker 0 has woken tid once more, and worker 1 has polled it. tid has dropped connection 6, and is finished.
//   Then nothing happens any more.
//
// The logs of the reactor of worker 0 and of tid are those of the run without a steal.

verus! {

// === The logs in state n ===

pub open spec fn place(task: TaskId, turn: nat, hop: nat) -> Entry { Entry { task, turn, hop } }

pub open spec fn joins(entry: Entry, how: How) -> QueueEvent { QueueEvent::Joined { entry, how, ahead: 0 } }

pub open spec fn accepting_queue(tid: TaskId) -> QueueLog {
  seq![
    joins(place(tid, 0, 0), How::Spawned),
    QueueEvent::StolenBy { entry: place(tid, 0, 0), thief: 1 },
    joins(place(second(tid), 0, 0), How::Spawned),
    QueueEvent::Taken(place(second(tid), 0, 0)),
  ]
}

pub open spec fn accepting_len(n: nat) -> int { if n < 1 { 1 } else if n < 2 { 2 } else if n < 3 { 3 } else { 4 } }

pub open spec fn stealing_queue(tid: TaskId) -> QueueLog {
  seq![
    joins(place(tid, 0, 1), How::StolenFrom(0)),
    QueueEvent::Taken(place(tid, 0, 1)),
    QueueEvent::Waking { task: tid, turn: 1 },
    joins(place(tid, 1, 0), How::Woken),
    QueueEvent::Taken(place(tid, 1, 0)),
    QueueEvent::Waking { task: tid, turn: 2 },
    joins(place(tid, 2, 0), How::Woken),
    QueueEvent::Taken(place(tid, 2, 0)),
  ]
}

pub open spec fn stealing_len(n: nat) -> int { if n < 2 { 0 } else if n < 4 { 2 } else if n < 5 { 5 } else { 8 } }

pub open spec fn accepting_worker(tid: TaskId) -> WorkerLog {
  let q = accepting_queue(tid);
  seq![
    WorkerEvent::TickBegin,
    // State 2.
    WorkerEvent::Saw(q[0]), WorkerEvent::Saw(q[1]), WorkerEvent::FoundEmpty, WorkerEvent::TickEnd,
    // State 3.
    WorkerEvent::TickBegin, WorkerEvent::Saw(q[2]), WorkerEvent::Saw(q[3]),
    WorkerEvent::Polled { task: second(tid), turn: 1, ready: false }, WorkerEvent::FoundEmpty, WorkerEvent::TickEnd,
    // State 5.
    WorkerEvent::TickBegin, WorkerEvent::FoundEmpty, WorkerEvent::TickEnd,
  ]
}

pub open spec fn accepting_did(n: nat) -> int { if n < 2 { 1 } else if n < 3 { 5 } else if n < 5 { 11 } else { 14 } }

pub open spec fn stealing_worker(tid: TaskId) -> WorkerLog {
  let q = stealing_queue(tid);
  seq![
    // It finds nothing, so it steals.
    WorkerEvent::TickBegin, WorkerEvent::FoundEmpty,
    // State 2.
    WorkerEvent::Saw(q[0]), WorkerEvent::Saw(q[1]), WorkerEvent::Polled { task: tid, turn: 1, ready: false },
    WorkerEvent::FoundEmpty, WorkerEvent::TickEnd,
    // State 4.
    WorkerEvent::TickBegin, WorkerEvent::Saw(q[2]), WorkerEvent::Saw(q[3]), WorkerEvent::Saw(q[4]),
    WorkerEvent::Polled { task: tid, turn: 2, ready: false }, WorkerEvent::FoundEmpty, WorkerEvent::TickEnd,
    // State 5.
    WorkerEvent::TickBegin, WorkerEvent::Saw(q[5]), WorkerEvent::Saw(q[6]), WorkerEvent::Saw(q[7]),
    WorkerEvent::Polled { task: tid, turn: 3, ready: true }, WorkerEvent::FoundEmpty, WorkerEvent::TickEnd,
  ]
}

pub open spec fn stealing_did(n: nat) -> int { if n < 2 { 2 } else if n < 4 { 7 } else if n < 5 { 14 } else { 21 } }

/// The reactor of worker 0. In state 3 it has called the waker, and tid is not polled yet.
pub open spec fn accepting_reactor(n: nat) -> rl::Log {
  if n < 2 { server_reactor(0) }
  else if n < 3 { server_reactor(1) }
  else if n < 4 { server_reactor(2).take(37) }
  else if n < 5 { server_reactor(2) }
  else { server_reactor(3) }
}

/// The reactor of worker 1 has no socket and no timer.
pub open spec fn idle_rounds(n: nat) -> rl::Log
  decreases n,
{
  if n == 0 { seq![] } else { idle_rounds((n - 1) as nat) + quiet_round() }
}

pub open spec fn stealing_rounds(n: nat) -> nat { if n < 2 { 0 } else if n < 4 { 1 } else if n < 5 { 2 } else { 3 } }

/// How often tid was polled.
pub open spec fn polls_until(n: nat) -> nat { if n < 2 { 0 } else if n < 4 { 1 } else if n < 5 { 2 } else { 3 } }

/// Both waits of tid are with worker 0.
pub open spec fn where_it_waits(tid: TaskId, n: nat) -> Map<(TaskId, int), (Wid, int)> {
  let one = Map::empty().insert((tid, 1int), (0int, 17int));
  if n < 2 { Map::empty() } else if n < 4 { one } else { one.insert((tid, 4int), (0int, 38int)) }
}

pub open spec fn stolen_run(tid: TaskId, limits: Limits, n: nat) -> RuntimeState {
  RuntimeState {
    workers: seq![
      WorkerLogs {
        queue: accepting_queue(tid).take(accepting_len(n)),
        worker: accepting_worker(tid).take(accepting_did(n)),
        reactor: accepting_reactor(n),
      },
      WorkerLogs {
        queue: stealing_queue(tid).take(stealing_len(n)),
        worker: stealing_worker(tid).take(stealing_did(n)),
        reactor: idle_rounds(stealing_rounds(n)),
      },
    ],
    tasks: if n < 2 { Map::empty() } else { Map::empty().insert(tid, handler_log(polls_until(n))) },
    events: where_it_waits(tid, n),
    limits,
  }
}

pub open spec fn enough_for_the_steal(limits: Limits) -> bool {
  // A tick has two turns at least, or the logs would look otherwise.
  limits.per_tick >= 2 && limits.max_queue >= 1 && limits.max_polls >= 3 && limits.max_steals >= 1 && limits.max_io_rounds >= 2
}

// === The queues ===

/// After i events of the first queue only one of the two tasks can wait there.
proof fn accepting_waits(tid: TaskId, i: int)
  requires
    0 <= i <= 4,
  ensures
    waiting(accepting_queue(tid).take(i)) == if i == 1 {
      seq![place(tid, 0, 0)]
    } else if i == 3 {
      seq![place(second(tid), 0, 0)]
    } else {
      seq![]
    },
  decreases i,
{
  let q = accepting_queue(tid);
  if i > 0 {
    accepting_waits(tid, i - 1);
    assert(q.take(i).drop_last() =~= q.take(i - 1));
    assert(q.take(i).last() == q[i - 1]);
    one_in_one_out(place(tid, 0, 0));
    one_in_one_out(place(second(tid), 0, 0));
  }
}

proof fn one_in_one_out(e: Entry)
  ensures
    Seq::<Entry>::empty().insert(0, e) =~= seq![e],
    seq![e].remove_value(e) =~= Seq::<Entry>::empty(),
    seq![e].contains(e),
    seq![e].index_of(e) == 0,
{
  let one = seq![e];
  assert(one[0] == e);
  assert(one.contains(e));
  assert(one.index_of(e) == 0);
  one.index_of_first_ensures(e);
  assert(one.remove(0) =~= Seq::<Entry>::empty());
  assert(one.remove_value(e) == one.remove(0));
}

proof fn stealing_waits(tid: TaskId, i: int)
  requires
    0 <= i <= 8,
  ensures
    waiting(stealing_queue(tid).take(i)) == if i == 1 {
      seq![place(tid, 0, 1)]
    } else if i == 4 {
      seq![place(tid, 1, 0)]
    } else if i == 7 {
      seq![place(tid, 2, 0)]
    } else {
      seq![]
    },
  decreases i,
{
  let q = stealing_queue(tid);
  if i > 0 {
    stealing_waits(tid, i - 1);
    assert(q.take(i).drop_last() =~= q.take(i - 1));
    assert(q.take(i).last() == q[i - 1]);
    one_in_one_out(place(tid, 0, 1));
    one_in_one_out(place(tid, 1, 0));
    one_in_one_out(place(tid, 2, 0));
  }
}

// === What the workers saw ===

spec fn accepting_saw(i: int) -> int { if i < 2 { 0 } else if i < 3 { 1 } else if i < 7 { 2 } else if i < 8 { 3 } else { 4 } }

proof fn accepting_sees(tid: TaskId, i: int)
  requires
    0 <= i <= 14,
  ensures
    seen(accepting_worker(tid).take(i)) == accepting_queue(tid).take(accepting_saw(i)),
  decreases i,
{
  let (l, q) = (accepting_worker(tid), accepting_queue(tid));
  if i > 0 {
    accepting_sees(tid, i - 1);
    assert(l.take(i).drop_last() =~= l.take(i - 1));
    assert(l.take(i).last() == l[i - 1]);
  }
  assert(seen(l.take(i)) =~= q.take(accepting_saw(i)));
}

spec fn stealing_saw(i: int) -> int {
  if i < 3 { 0 } else if i < 4 { 1 } else if i < 9 { 2 } else if i < 10 { 3 } else if i < 11 { 4 }
  else if i < 16 { 5 } else if i < 17 { 6 } else if i < 18 { 7 } else { 8 }
}

proof fn stealing_sees(tid: TaskId, i: int)
  requires
    0 <= i <= 21,
  ensures
    seen(stealing_worker(tid).take(i)) == stealing_queue(tid).take(stealing_saw(i)),
  decreases i,
{
  let (l, q) = (stealing_worker(tid), stealing_queue(tid));
  if i > 0 {
    stealing_sees(tid, i - 1);
    assert(l.take(i).drop_last() =~= l.take(i - 1));
    assert(l.take(i).last() == l[i - 1]);
  }
  assert(seen(l.take(i)) =~= q.take(stealing_saw(i)));
}

// === Worker 0 keeps to the rules ===

/// The worker that took the task at j may get its wake at i.
proof fn a_wake_is_ok(s: RuntimeState, w: Wid, j: int, i: int, tid: TaskId, turn: nat)
  requires
    s.workers[w].queue[i] == (QueueEvent::Waking { task: tid, turn }),
    j < i && is_taken_at(s.workers[w].queue, j, tid, turn),
  ensures
    queue_event_ok(s, w, i),
{
  let q = s.workers[w].queue;
  let e = q[i];
  assert(e->Waking_task == tid && e->Waking_turn == turn);
  assert(exists |k: int| k < i && #[trigger] is_taken_at(q, k, tid, turn));
  // Without this the solver does not see the rule.
  assert(match e { QueueEvent::Waking { task, turn } => exists |k: int| k < i && #[trigger] is_taken_at(q, k, task, turn), _ => true });
}

proof fn a_poll_is_ok(l: WorkerLog, per_tick: nat, j: int, i: int, tid: TaskId, turn: nat)
  requires
    l[i] is Polled && l[i]->task == tid && l[i]->turn == turn,
    is_taken_at(seen(l.take(i)), j, tid, turn),
  ensures
    worker_event_ok(l, per_tick, i),
{
}

#[verifier::rlimit(60)]
proof fn accepting_queue_ok(tid: TaskId, limits: Limits, n: nat, i: int)
  requires
    0 <= i < accepting_len(n),
  ensures
    queue_event_ok(stolen_run(tid, limits, n), 0, i),
{
  let s = stolen_run(tid, limits, n);
  let q = s.workers[0].queue;
  assert(q.take(i) =~= accepting_queue(tid).take(i));
  assert(q[i] == accepting_queue(tid)[i]);
  accepting_waits(tid, i);
  one_in_one_out(place(tid, 0, 0));
}

#[verifier::rlimit(60)]
proof fn accepting_worker_ok(tid: TaskId, limits: Limits, n: nat, i: int)
  requires
    0 <= i < accepting_did(n),
  ensures
    worker_event_ok(stolen_run(tid, limits, n).workers[0].worker, limits.per_tick, i),
{
  let l = stolen_run(tid, limits, n).workers[0].worker;
  let whole = accepting_worker(tid);
  let q = accepting_queue(tid);
  assert(l.take(i) =~= whole.take(i));
  assert(forall |j: int| 0 <= j < l.len() ==> #[trigger] l[j] == whole[j]);
  accepting_sees(tid, i);
  accepting_waits(tid, accepting_saw(i));
  if i == 8 { a_poll_is_ok(l, limits.per_tick, 3, i, second(tid), 1); }
  if i == 3 || i == 9 || i == 12 { assert(waiting(seen(l.take(i))).len() == 0); assert(worker_event_ok(l, limits.per_tick, i)); }
  if i == 4 || i == 10 || i == 13 {
    let (b, empty) = if i == 4 { (0int, 3int) } else if i == 10 { (5, 9) } else { (11, 12) };
    assert(is_tick(l, b, i));
    assert(b < empty < i && l[empty] is FoundEmpty);
    assert(exists |j: int| b < j < i && #[trigger] l[j] is FoundEmpty);
    assert forall |j: int, t: TaskId, turn: nat| #[trigger] is_taken_at(seen(l.take(i)), j, t, turn) implies
      poll_has_ended(l, t, turn) by {
      assert(j == 3 && q[3] == QueueEvent::Taken(place(second(tid), 0, 0)));
      assert(poll_ended(l, 8, t, turn, false));
    }
  }
}

// === Worker 1 keeps to the rules ===

#[verifier::rlimit(100)]
proof fn stealing_queue_ok(tid: TaskId, limits: Limits, n: nat, i: int)
  requires
    0 <= i < stealing_len(n),
  ensures
    queue_event_ok(stolen_run(tid, limits, n), 1, i),
{
  let s = stolen_run(tid, limits, n);
  let q = s.workers[1].queue;
  let whole = stealing_queue(tid);
  assert(q.take(i) =~= whole.take(i));
  assert(forall |j: int| 0 <= j < q.len() ==> #[trigger] q[j] == whole[j]);
  stealing_waits(tid, i);
  if i == 0 {
    let from = s.workers[0].queue;
    assert(from[1] == accepting_queue(tid)[1]);
    assert(from.contains(QueueEvent::StolenBy { entry: place(tid, 0, 0), thief: 1 }));
  }
  if i == 2 { a_wake_is_ok(s, 1, 1, i, tid, 1); }
  if i == 5 { a_wake_is_ok(s, 1, 4, i, tid, 2); }
  if i == 3 { assert(q.take(i)[2] == whole[2]); assert(was_woken(q.take(i), tid, 1)); assert(queue_event_ok(s, 1, i)); }
  if i == 6 { assert(q.take(i)[5] == whole[5]); assert(was_woken(q.take(i), tid, 2)); assert(queue_event_ok(s, 1, i)); }
  if i == 0 { assert(queue_event_ok(s, 1, i)); }
  if i == 1 || i == 4 || i == 7 { assert(queue_event_ok(s, 1, i)); }
}

#[verifier::rlimit(100)]
proof fn stealing_worker_ok(tid: TaskId, limits: Limits, n: nat, i: int)
  requires
    0 <= i < stealing_did(n),
  ensures
    worker_event_ok(stolen_run(tid, limits, n).workers[1].worker, limits.per_tick, i),
{
  let l = stolen_run(tid, limits, n).workers[1].worker;
  let whole = stealing_worker(tid);
  let q = stealing_queue(tid);
  assert(l.take(i) =~= whole.take(i));
  assert(forall |j: int| 0 <= j < l.len() ==> #[trigger] l[j] == whole[j]);
  stealing_sees(tid, i);
  stealing_waits(tid, stealing_saw(i));
  if i == 4 { a_poll_is_ok(l, limits.per_tick, 1, i, tid, 1); }
  if i == 11 { a_poll_is_ok(l, limits.per_tick, 4, i, tid, 2); }
  if i == 18 { a_poll_is_ok(l, limits.per_tick, 7, i, tid, 3); }
  if i == 1 || i == 5 || i == 12 || i == 19 { assert(worker_event_ok(l, limits.per_tick, i)); }
  if i == 6 || i == 13 || i == 20 {
    let (b, empty) = if i == 6 { (0int, 5int) } else if i == 13 { (7, 12) } else { (14, 19) };
    assert(is_tick(l, b, i));
    assert(b < empty < i && l[empty] is FoundEmpty);
    assert(exists |j: int| b < j < i && #[trigger] l[j] is FoundEmpty);
    assert forall |j: int, t: TaskId, turn: nat| #[trigger] is_taken_at(seen(l.take(i)), j, t, turn) implies
      poll_has_ended(l, t, turn) by {
      assert(j == 1 || j == 4 || j == 7);
      assert(poll_ended(l, if j == 1 { 4 } else if j == 4 { 11 } else { 18 }, t, turn, j == 7));
    }
  }
}

// === The reactors ===

proof fn idle_rounds_are(n: nat)
  ensures
    forall |i: int| 0 <= i < idle_rounds(n).len() ==> quiet(#[trigger] idle_rounds(n)[i]),
  decreases n,
{
  if n > 0 {
    idle_rounds_are((n - 1) as nat);
    let (l, l2) = (idle_rounds((n - 1) as nat), idle_rounds(n));
    assert forall |i: int| 0 <= i < l2.len() implies quiet(#[trigger] l2[i]) by {
      if i < l.len() { assert(quiet(l[i])); } else { assert(l2[i] == quiet_round()[i - l.len()]); }
    }
  }
}

/// Nothing was registered, so there is nothing that the rules ask for.
#[verifier::rlimit(100)]
proof fn an_idle_log_keeps_rules(l: rl::Log)
  requires
    park_rules(l),
    forall |i: int| 0 <= i < l.len() ==> quiet(#[trigger] l[i]),
  ensures
    reactor_inv(l),
{
  assert forall |i: int| #![trigger rl::is_succ_register_timer_at(l, i)] #![trigger rl::is_wake_task_at(l, i)]
    #![trigger rl::io_syscall_registered_at(l, i)] #![trigger rl::io_syscall_register_at(l, i)]
    #![trigger rl::io_syscall_deregistered_at(l, i)] #![trigger rl::is_succ_set_waker_at(l, i)]
    #![trigger rl::is_io_event_ready_at(l, i)] #![trigger rl::is_inbound_register_io_end_at(l, i)]
    #![trigger rl::is_inbound_deregister_io_end_at(l, i)]
    ({
      &&& !rl::is_succ_register_timer_at(l, i) && !rl::is_wake_task_at(l, i)
      &&& !rl::io_syscall_registered_at(l, i) && !rl::io_syscall_register_at(l, i) && !rl::io_syscall_deregistered_at(l, i)
      &&& !rl::is_succ_set_waker_at(l, i) && !rl::is_io_event_ready_at(l, i)
      &&& !rl::is_inbound_register_io_end_at(l, i) && !rl::is_inbound_deregister_io_end_at(l, i)
    }) by {
    if 0 <= i < l.len() { assert(quiet(l[i])); }
  }
}

proof fn idle_rounds_ok(n: nat)
  ensures
    park_rules(idle_rounds(n)) && reactor_inv(idle_rounds(n)),
    n >= 1 ==> reactor_progress(idle_rounds((n - 1) as nat), idle_rounds(n)),
  decreases n,
{
  idle_rounds_are(n);
  if n > 0 {
    let before = (n - 1) as nat;
    idle_rounds_ok(before);
    let (l, l2, r) = (idle_rounds(before), idle_rounds(n), quiet_round());
    let m = l.len() as int;
    assert(rl::is_prefix_of(l, l2)) by { assert(l =~= l2.subrange(0, m)); }
    assert(l2[m] == r[0] && l2[m + 1] == r[1] && l2[m + 2] == r[2] && l2[m + 3] == r[3]);
    one_more_round(l, l2, m, m + 3);
  }
  an_idle_log_keeps_rules(idle_rounds(n));
}

/// Worker 0's reactor did a round and called the waker of tid.
#[verifier::rlimit(100)]
proof fn waker_was_just_called()
  ensures
    ({
      let (l, l2) = (server_reactor(1), server_reactor(2).take(37));
      &&& busy_first(l2, 37) && reactor_inv(l2) && reactor_progress(l, l2)
      &&& l2[17] == server_event(17) && socket_waker_called(l2, 17)
    }),
{
  let (l, whole) = (server_reactor(1), server_reactor(2));
  let l2 = whole.take(37);
  server_rounds_rules(1);
  server_rounds_rules(2);
  assert(forall |i: int| 0 <= i < 37 ==> #[trigger] l2[i] == server_event(i)) by {
    assert forall |i: int| 0 <= i < 37 implies #[trigger] l2[i] == server_event(i) by { assert(l2[i] == whole[i]); }
  }
  assert(rl::is_prefix_of(l, l2)) by {
    assert forall |i: int| 0 <= i < l.len() implies l[i] == l2[i] by { assert(l[i] == server_event(i)); }
    assert(l =~= l2.subrange(0, l.len() as int));
  }
  one_more_server_round(l, l2, 37, 31, 36);
  server_does(l2, 37, 35);
  assert(l2[35] == server_event(35));
}

proof fn accepting_reactor_ok(n: nat)
  ensures
    reactor_inv(accepting_reactor(n)),
{
  server_rounds_rules(0);
  server_rounds_rules(1);
  server_rounds_rules(2);
  server_rounds_rules(3);
  waker_was_just_called();
}

/// It only grows.
#[verifier::rlimit(60)]
proof fn accepting_reactor_grows(n: nat)
  requires
    n >= 1,
  ensures
    accepting_reactor((n - 1) as nat).is_prefix_of(accepting_reactor(n)),
{
  let (l, l2) = (accepting_reactor((n - 1) as nat), accepting_reactor(n));
  server_rounds_rules(0);
  server_rounds_rules(1);
  server_rounds_rules(2);
  server_rounds_rules(3);
  waker_was_just_called();
  assert(l =~= l2.subrange(0, l.len() as int)) by {
    assert forall |i: int| 0 <= i < l.len() implies l[i] == l2[i] by {
      if n <= 5 { assert(l[i] == server_event(i) && l2[i] == server_event(i)); }
    }
  }
}

// === Each state ===

proof fn entries_ok(tid: TaskId, limits: Limits, n: nat)
  ensures
    entries_are_unique(stolen_run(tid, limits, n)),
{
  let s = stolen_run(tid, limits, n);
  assert forall |w: Wid, i: int, v: Wid, j: int, e: Entry| #[trigger] joins_at(s, w, i, e) && #[trigger] joins_at(s, v, j, e)
    implies w == v && i == j by {
    joins_here(tid, limits, n, w, i, e);
    joins_here(tid, limits, n, v, j, e);
  }
}

proof fn joins_here(tid: TaskId, limits: Limits, n: nat, w: Wid, i: int, e: Entry)
  requires
    joins_at(stolen_run(tid, limits, n), w, i, e),
  ensures
    w == 0 && i == 0 && e == place(tid, 0, 0) || w == 0 && i == 2 && e == place(second(tid), 0, 0)
      || w == 1 && i == 0 && e == place(tid, 0, 1) || w == 1 && i == 3 && e == place(tid, 1, 0)
      || w == 1 && i == 6 && e == place(tid, 2, 0),
{
  let q = stolen_run(tid, limits, n).workers[w].queue;
  if w == 0 { assert(q[i] == accepting_queue(tid)[i]); } else { assert(q[i] == stealing_queue(tid)[i]); }
}

/// Which polls have ended.
proof fn polls_are(tid: TaskId, limits: Limits, n: nat, w: Wid, i: int, t: TaskId, turn: nat, ready: bool)
  requires
    0 <= w < 2,
    poll_ended(stolen_run(tid, limits, n).workers[w].worker, i, t, turn, ready),
  ensures
    w == 0 ==> n >= 3 && t == second(tid) && turn == 1 && !ready,
    w == 1 ==> t == tid && ready == (turn == 3)
      && (n >= 2 && i == 4 && turn == 1 || n >= 4 && i == 11 && turn == 2 || n >= 5 && i == 18 && turn == 3),
{
  let l = stolen_run(tid, limits, n).workers[w].worker;
  if w == 0 { assert(l[i] == accepting_worker(tid)[i]); } else { assert(l[i] == stealing_worker(tid)[i]); }
}

/// Who was woken.
proof fn wakes_are(tid: TaskId, limits: Limits, n: nat, w: Wid, t: TaskId, turn: nat)
  requires
    0 <= w < 2,
  ensures
    ({
      let q = stolen_run(tid, limits, n).workers[w].queue;
      &&& was_woken(q, t, turn) <==> w == 1 && t == tid && (n >= 4 && turn == 1 || n >= 5 && turn == 2)
      &&& was_woken(q, t, turn) ==> joined_woken(q, t, turn)
    }),
{
  let q = stolen_run(tid, limits, n).workers[w].queue;
  let e = QueueEvent::Waking { task: t, turn };
  if q.contains(e) {
    let i = q.index_of(e);
    if w == 0 { assert(q[i] == accepting_queue(tid)[i]); } else { assert(q[i] == stealing_queue(tid)[i]); }
  }
  if w == 1 && n >= 4 {
    assert(q[2] == stealing_queue(tid)[2] && q[3] == stealing_queue(tid)[3]);
    assert(q.contains(QueueEvent::Waking { task: tid, turn: 1 }));
  }
  if w == 1 && n >= 5 {
    assert(q[5] == stealing_queue(tid)[5] && q[6] == stealing_queue(tid)[6]);
    assert(q.contains(QueueEvent::Waking { task: tid, turn: 2 }));
  }
}

/// tid waits in a queue only at the start.
proof fn queues_are(tid: TaskId, limits: Limits, n: nat, w: Wid)
  requires
    0 <= w < 2,
  ensures
    waiting(stolen_run(tid, limits, n).workers[w].queue) == if w == 0 && n == 0 {
      seq![place(tid, 0, 0)]
    } else if w == 0 && n == 2 {
      seq![place(second(tid), 0, 0)]
    } else {
      seq![]
    },
{
  accepting_waits(tid, accepting_len(n));
  stealing_waits(tid, stealing_len(n));
}

/// tid is idle only with worker 1, after its first poll and after its second one.
proof fn idle_when(tid: TaskId, limits: Limits, n: nat, w: Wid, turn: nat, i: int)
  requires
    is_idle(stolen_run(tid, limits, n), w, tid, turn, i),
  ensures
    w == 1 && 2 <= n <= 4 && turn == polls_until(n),
{
  polls_are(tid, limits, n, w, i, tid, turn, false);
  wakes_are(tid, limits, n, w, tid, turn);
}

proof fn is_idle_then(tid: TaskId, limits: Limits, n: nat)
  requires
    2 <= n <= 4,
  ensures
    is_idle(stolen_run(tid, limits, n), 1, tid, polls_until(n), if n < 4 { 4 } else { 11 }),
{
  let s = stolen_run(tid, limits, n);
  let turn = polls_until(n);
  wakes_are(tid, limits, n, 1, tid, turn);
  let j = if n < 4 { 1int } else { 4 };
  assert(s.workers[1].queue[j] == stealing_queue(tid)[j]);
  assert(is_taken_at(s.workers[1].queue, j, tid, turn));
}

#[verifier::rlimit(60)]
proof fn rules_hold(tid: TaskId, limits: Limits, n: nat)
  requires
    enough_for_the_steal(limits),
  ensures
    runtime_ok(stolen_run(tid, limits, n)),
{
  let s = stolen_run(tid, limits, n);
  entries_ok(tid, limits, n);
  assert forall |w: Wid| s.has_worker(w) implies #[trigger] worker_ok(s, w) by {
    let l = s.workers[w];
    if w == 0 {
      assert forall |i: int| 0 <= i < l.queue.len() implies #[trigger] queue_event_ok(s, 0, i) by {
        accepting_queue_ok(tid, limits, n, i);
      }
      assert forall |i: int| 0 <= i < l.worker.len() implies #[trigger] worker_event_ok(l.worker, limits.per_tick, i) by {
        accepting_worker_ok(tid, limits, n, i);
      }
      accepting_sees(tid, accepting_did(n));
      assert(seen(l.worker) =~= l.queue.take(accepting_saw(accepting_did(n))));
      accepting_reactor_ok(n);
    } else {
      assert forall |i: int| 0 <= i < l.queue.len() implies #[trigger] queue_event_ok(s, 1, i) by {
        stealing_queue_ok(tid, limits, n, i);
      }
      assert forall |i: int| 0 <= i < l.worker.len() implies #[trigger] worker_event_ok(l.worker, limits.per_tick, i) by {
        stealing_worker_ok(tid, limits, n, i);
      }
      stealing_sees(tid, stealing_did(n));
      assert(seen(l.worker) =~= l.queue.take(stealing_saw(stealing_did(n))));
      idle_rounds_ok(stealing_rounds(n));
    }
    assert forall |i: int, t: TaskId, turn: nat| #[trigger] poll_ended(l.worker, i, t, turn, true) implies
      !was_woken(l.queue, t, turn) by {
      polls_are(tid, limits, n, w, i, t, turn, true);
      wakes_are(tid, limits, n, w, t, turn);
    }
  }
}

/// What tid waits for in states 2 to 4: connection 6, with worker 0.
#[verifier::rlimit(60)]
proof fn it_waits_with_worker_0(tid: TaskId, limits: Limits, n: nat)
  requires
    2 <= n <= 4,
  ensures
    ({
      let s = stolen_run(tid, limits, n);
      let (l, op) = (s.tasks[tid], if n < 4 { 1int } else { 4 });
      let last = l.len() - 1;
      &&& s.tasks.contains_key(tid) && l == handler_log(polls_until(n)) && last == op + 1
      &&& utilities_inv(l) && task_log_ends_with_pending(l) && l[op] == reads(6)
      &&& ul::waits_for_socket(l, op, true, last)
      &&& forall |t: int, reading: bool| #[trigger] ul::waits_for_socket(l, t, reading, last) ==> t == op && reading
      &&& forall |t: int| !#[trigger] ul::waits_for_timer(l, t, last)
      &&& !ul::has_defer_in_current_poll(l, last) && !waits_only_for_task_wake(l)
      &&& forall |t: int| #[trigger] waits_since(l, t) ==> t == op
      &&& wait_is_logged(s, tid, op) && s.events[(tid, op)] == (0int, if n < 4 { 17int } else { 38 })
      &&& waits_since(l, op)
    }),
{
  let s = stolen_run(tid, limits, n);
  let k = polls_until(n);
  let op = if n < 4 { 1int } else { 4 };
  handler_waits(k);
  handler_does(k, op);
  handler_does(k, op + 1);
  server_rounds_rules(1);
  server_rounds_rules(2);
  waker_was_just_called();
  let r = if n < 4 { 17int } else { 38 };
  assert(s.workers[0].reactor[r] == server_event(r));
  assert(is_event_of(server_event(r), reads(6)));
  assert(ul::has_active_io_with_waker(s.tasks[tid], s.tasks[tid].len() - 1));
}

#[verifier::rlimit(60)]
proof fn state_is_ok(tid: TaskId, limits: Limits, n: nat)
  requires
    enough_for_the_steal(limits),
  ensures
    runtime_ok(stolen_run(tid, limits, n)),
    task_logs_fit(stolen_run(tid, limits, n), tid),
    environment_ok(stolen_run(tid, limits, n), tid),
{
  let s = stolen_run(tid, limits, n);
  rules_hold(tid, limits, n);
  if 2 <= n <= 4 { it_waits_with_worker_0(tid, limits, n); }
  assert(task_logs_fit(s, tid)) by {
    assert forall |w: Wid, turn: nat, i: int| #[trigger] is_idle(s, w, tid, turn, i) implies 2 <= n <= 4 by {
      idle_when(tid, limits, n, w, turn, i);
    }
  }
  assert forall |w: Wid, turn: nat| !#[trigger] on_its_way_to(s, w, tid, turn) by {
    if s.has_worker(w) { wakes_are(tid, limits, n, w, tid, turn); }
  }
  assert(somebody_wakes_in_time(s, tid)) by {
    assert forall |w: Wid, turn: nat, i: int| #[trigger] poll_ended(s.workers[w].worker, i, tid, turn, false)
      && (is_with(s, w, tid, turn) || on_its_way_to(s, w, tid, turn)) implies !waits_only_for_task_wake(s.tasks[tid]) by {
      idle_when(tid, limits, n, w, turn, i);
    }
  }
  assert forall |w: Wid, k: int| #[trigger] waits_at(s, w, tid, k) implies w == 0 && n == 0 && k == 0 by {
    queues_are(tid, limits, n, w);
  }
  queues_are(tid, limits, n, 0);
  if n == 0 {
    let q = s.workers[0].queue;
    assert(q.drop_last() =~= seq![]);
    assert(waiting(q.drop_last()) =~= seq![]);
    assert(n_put_before(q, place(tid, 0, 0)) == 0) by { reveal_with_fuel(n_put_before, 2); }
  }
  assert(polls_are_limited(s, tid)) by {
    assert forall |w: Wid, i: int, turn: nat| s.has_worker(w) && #[trigger] poll_ended(s.workers[w].worker, i, tid, turn, false)
      implies turn < limits.max_polls by { polls_are(tid, limits, n, w, i, tid, turn, false); }
  }
  assert(timers_and_sockets_behave(s, tid)) by {
    if exists |w: Wid, turn: nat, i: int| is_idle(s, w, tid, turn, i) {
      let (w, turn, i) = choose |w: Wid, turn: nat, i: int| is_idle(s, w, tid, turn, i);
      idle_when(tid, limits, n, w, turn, i);
      waker_was_just_called();
      if n == 2 { handler_is_left_alone(tid, arbitrary(), 1); }
      if n == 4 { handler_is_left_alone(tid, arbitrary(), 2); }
    }
  }
}

// === Each step ===

/// Only in state 1 is a task in the hands of a thief.
proof fn no_task_in_hands(tid: TaskId, limits: Limits, n: nat, w: Wid, t: TaskId, a: Wid, i: int)
  requires
    n != 1,
  ensures
    !is_stolen_at(stolen_run(tid, limits, n), w, t, a, i),
{
  let s = stolen_run(tid, limits, n);
  if is_stolen_at(s, w, t, a, i) {
    if a == 0 {
      assert(s.workers[0].queue[i] == accepting_queue(tid)[i]);
      assert(n >= 2 && i == 1 && w == 1);
      assert(next_hop(place(tid, 0, 0)) == place(tid, 0, 1));
      assert(s.workers[1].queue[0] == stealing_queue(tid)[0]);
    } else {
      assert(s.workers[1].queue[i] == stealing_queue(tid)[i]);
    }
  }
}

#[verifier::rlimit(100)]
proof fn a_tick_does_its_work(tid: TaskId, limits: Limits, n: nat, w: Wid)
  requires
    n >= 1,
    0 <= w < 2,
    did_a_tick(stolen_run(tid, limits, (n - 1) as nat), stolen_run(tid, limits, n), w),
  ensures
    tick_did_its_work(stolen_run(tid, limits, (n - 1) as nat), stolen_run(tid, limits, n), w),
{
  let (s, s2) = (stolen_run(tid, limits, (n - 1) as nat), stolen_run(tid, limits, n));
  let (l, l2) = (s.workers[w], s2.workers[w]);
  let (b, e) = choose |b: int, e: int| l.worker.len() <= b && #[trigger] is_tick(l2.worker, b, e);
  assert(l2.worker[b] is TickBegin);
  if w == 0 {
    assert(l2.worker[b] == accepting_worker(tid)[b]);
    assert(n == 3 || n == 5);
    accepting_sees(tid, accepting_did(n));
    assert(l.queue =~= seen(l2.worker).subrange(0, l.queue.len() as int));
    server_rounds_rules(1);
    server_rounds_rules(2);
    waker_was_just_called();
    server_rounds_grow(3);
    assert(l.reactor =~= l.reactor.subrange(0, l.reactor.len() as int));
    assert(l2.reactor =~= l2.reactor.subrange(0, l2.reactor.len() as int));
    assert(reactor_progress(l.reactor, l2.reactor));
  } else {
    assert(l2.worker[b] == stealing_worker(tid)[b]);
    assert(n == 4 || n == 5);
    stealing_sees(tid, stealing_did(n));
    assert(l.queue =~= seen(l2.worker).subrange(0, l.queue.len() as int));
    idle_rounds_ok(stealing_rounds(n));
    assert(l.reactor =~= l.reactor.subrange(0, l.reactor.len() as int));
    assert(l2.reactor =~= l2.reactor.subrange(0, l2.reactor.len() as int));
    assert(reactor_progress(l.reactor, l2.reactor));
  }
  assert(did_a_round(l.reactor, l2.reactor));
  assert forall |t: TaskId, a: Wid, i: int| #[trigger] is_stolen_at(s, w, t, a, i) implies !is_stolen_at(s2, w, t, a, i) by {
    no_task_in_hands(tid, limits, n, w, t, a, i);
  }
}

#[verifier::rlimit(100)]
proof fn it_only_grows(tid: TaskId, limits: Limits, n: nat)
  requires
    n >= 1,
  ensures
    logs_grow(stolen_run(tid, limits, (n - 1) as nat), stolen_run(tid, limits, n)),
{
  let before = (n - 1) as nat;
  let (s, s2) = (stolen_run(tid, limits, before), stolen_run(tid, limits, n));
  accepting_reactor_grows(n);
  assert forall |w: Wid| s.has_worker(w) implies worker_logs_grow(#[trigger] s.workers[w], s2.workers[w]) by {
    let (l, l2) = (s.workers[w], s2.workers[w]);
    assert(l.queue =~= l2.queue.subrange(0, l.queue.len() as int));
    assert(l.worker =~= l2.worker.subrange(0, l.worker.len() as int));
    if w == 1 {
      let (k, k2) = (stealing_rounds(before), stealing_rounds(n));
      if k < k2 { assert(l2.reactor == idle_rounds(k) + quiet_round()); }
      assert(l.reactor =~= l2.reactor.subrange(0, l.reactor.len() as int));
    }
  }
  if before >= 2 {
    let (a, b) = (polls_until(before), polls_until(n));
    handler_does(a, 0);
    handler_does(b, 0);
    assert(is_task_log_prefix(handler_log(a), handler_log(b)));
  }
}

/// While tid waits for its socket, only worker 0 counts.
proof fn depends_on_worker_0(tid: TaskId, limits: Limits, w: Wid)
  requires
    depends_on(stolen_run(tid, limits, 2), tid, w),
  ensures
    w == 0,
{
  let s = stolen_run(tid, limits, 2);
  it_waits_with_worker_0(tid, limits, 2);
  if s.has_worker(w) { queues_are(tid, limits, 2, w); }
  assert forall |a: Wid, i: int| !is_stolen_at(s, w, tid, a, i) by { no_task_in_hands(tid, limits, 2, w, tid, a, i); }
  assert forall |turn: nat| !on_its_way_to(s, w, tid, turn) by { if s.has_worker(w) { wakes_are(tid, limits, 2, w, tid, turn); } }
  assert forall |turn: nat| #[trigger] is_with(s, w, tid, turn) implies poll_has_ended(s.workers[w].worker, tid, turn) by {
    let q = s.workers[w].queue;
    let i = choose |i: int| is_taken_at(q, i, tid, turn);
    if w == 0 { assert(q[i] == accepting_queue(tid)[i]); } else { assert(q[i] == stealing_queue(tid)[i]); }
    is_idle_then(tid, limits, 2);
  }
  assert(waits_for_a_reactor(s, tid));
}

proof fn is_finished_then(tid: TaskId, limits: Limits, n: nat)
  requires
    n >= 5,
  ensures
    is_finished(stolen_run(tid, limits, n), tid),
{
  let s = stolen_run(tid, limits, n);
  assert(s.has_worker(1) && poll_ended(s.workers[1].worker, 18, tid, 3, true));
}

#[verifier::rlimit(100)]
proof fn step_is_ok(tid: TaskId, limits: Limits, n: nat)
  requires
    n >= 1,
    enough_for_the_steal(limits),
  ensures
    one_step(stolen_run(tid, limits, (n - 1) as nat), stolen_run(tid, limits, n), tid),
{
  let before = (n - 1) as nat;
  let (s, s2) = (stolen_run(tid, limits, before), stolen_run(tid, limits, n));
  state_is_ok(tid, limits, n);
  it_only_grows(tid, limits, n);
  assert forall |w: Wid| s.has_worker(w) && #[trigger] did_a_tick(s, s2, w) implies tick_did_its_work(s, s2, w) by {
    a_tick_does_its_work(tid, limits, n, w);
  }
  // The task is taken or stolen in each step but the third.
  if n == 1 {
    assert(s2.workers[0].queue[1] == accepting_queue(tid)[1]);
    assert(was_taken_or_stolen(s, s2, tid));
  } else if n == 2 || n == 4 || n == 5 {
    let i = if n == 2 { 1int } else if n == 4 { 4 } else { 7 };
    assert(s2.workers[1].queue[i] == stealing_queue(tid)[i]);
    assert(was_taken_or_stolen(s, s2, tid));
  } else if n == 3 {
    let l2 = s2.workers[0].worker;
    assert(forall |j: int| 0 <= j < l2.len() ==> #[trigger] l2[j] == accepting_worker(tid)[j]);
    assert(is_tick(l2, 5, 10));
    assert forall |w: Wid| #[trigger] depends_on(s, tid, w) implies did_a_tick(s, s2, w) by { depends_on_worker_0(tid, limits, w); }
  } else {
    is_finished_then(tid, limits, before);
  }
  assert((exists |w: Wid, turn: nat, i: int| is_idle(s, w, tid, turn, i)) && !was_taken_or_stolen(s, s2, tid)
    ==> s2.tasks[tid] == s.tasks[tid]) by {
    if exists |w: Wid, turn: nat, i: int| is_idle(s, w, tid, turn, i) {
      let (w, turn, i) = choose |w: Wid, turn: nat, i: int| is_idle(s, w, tid, turn, i);
      idle_when(tid, limits, before, w, turn, i);
    }
  }
  assert(called_waker_wakes(s, s2, tid)) by {
    assert forall |w: Wid, turn: nat, i: int| #[trigger] is_idle(s, w, tid, turn, i) && waker_was_called(s, tid) implies
      was_woken(s2.workers[w].queue, tid, turn) by {
      idle_when(tid, limits, before, w, turn, i);
      it_waits_with_worker_0(tid, limits, before);
      wakes_are(tid, limits, n, w, tid, turn);
      if before == 2 { handler_is_left_alone(tid, arbitrary(), 1); }
    }
  }
}

// === The run ===

pub proof fn the_run_with_a_steal(tid: TaskId, limits: Limits, n: nat)
  requires
    enough_for_the_steal(limits),
  ensures
    runs(stolen_run(tid, limits, 0), stolen_run(tid, limits, n), tid, n),
  decreases n,
{
  let start = stolen_run(tid, limits, 0);
  let step = |a: RuntimeState, b: RuntimeState| one_step(a, b, tid);
  let env = |a: RuntimeState, t: TaskId| environment_ok(a, t);
  if n == 0 {
    state_is_ok(tid, limits, 0);
    env_progress_n_zero(step, start, env, tid);
  } else {
    let before = (n - 1) as nat;
    the_run_with_a_steal(tid, limits, before);
    step_is_ok(tid, limits, n);
    state_is_ok(tid, limits, n);
    env_progress_n_step(step, start, stolen_run(tid, limits, before), stolen_run(tid, limits, n), before, env, tid);
  }
}

proof fn enough_steps(limits: Limits)
  requires
    limits.max_polls >= 3,
  ensures
    steps_to_finish(limits, 0) >= 5,
{
  assert(limits.max_polls * steps_between_polls(limits) >= 3 * 3) by (nonlinear_arith)
    requires limits.max_polls >= 3, steps_between_polls(limits) >= 3;
}

/// All that the theorem assumes holds in this run, from its start and for as many steps as the theorem asks for. Worker 1 stole
/// the task from worker 0 and finished it. Twice the task waited for a socket of worker 0 meanwhile.
#[verifier::rlimit(60)]
pub proof fn the_assumptions_can_hold_with_a_steal(tid: TaskId, limits: Limits)
  requires
    enough_for_the_steal(limits),
  ensures
    ({
      let start = stolen_run(tid, limits, 0);
      let n = steps_to_finish(limits, 0);
      let end = stolen_run(tid, limits, n);
      let polls = end.tasks[tid];
      &&& theorem_applies(start, 0, tid, 0)
      &&& runs(start, end, tid, n)
      &&& is_finished(end, tid)
      &&& end.workers[0].queue[1] == (QueueEvent::StolenBy { entry: place(tid, 0, 0), thief: 1 })
      &&& poll_ended(end.workers[1].worker, 18, tid, 3, true)
      &&& polls.len() == 9 && polls[1] == reads(6) && polls[4] == reads(6)
      &&& end.events[(tid, 1int)].0 == 0 && end.events[(tid, 4int)].0 == 0
    }),
{
  let n = steps_to_finish(limits, 0);
  let start = stolen_run(tid, limits, 0);
  state_is_ok(tid, limits, 0);
  queues_are(tid, limits, 0, 0);
  assert(waits_at(start, 0, tid, 0));
  the_run_with_a_steal(tid, limits, n);
  enough_steps(limits);
  is_finished_then(tid, limits, n);
  handler_does(3, 1);
  handler_does(3, 4);
  assert(polls_until(n) == 3 && stolen_run(tid, limits, n).tasks[tid] == handler_log(3));
  assert(stolen_run(tid, limits, n).workers[0].queue[1] == accepting_queue(tid)[1]);
}

}
