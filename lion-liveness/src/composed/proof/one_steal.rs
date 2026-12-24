use vstd::prelude::*;
use crate::composed::spec::runtime::WorkerId;
use crate::composed::spec::types::TaskId;
use crate::executor::invariants::fifo_task_selection::*;
use crate::executor::spec::events::*;
use crate::executor::spec::log::{Log as ExecutorLog, *};
use lion_executor_spec::fifo_queue::just_stolen;

// One steal moves our task forward: after it, at least one task fewer is ahead of ours.
//
// Two logs tell of a steal: that of the victim's queue (`StolenBy`), and that of the thief (`StolenFrom`). The lemmas speak of these two
// events only, not of when each worker saw them. No lemma depends on how many tasks a thief takes.

verus! {

/// Event i of the log v of the victim and event j of the log t of the thief tell of the same steal: the same tasks in the same order.
/// PROVEN in lion-executor of the logs of the queues: each `StolenFrom` belongs to one `StolenBy` (`each_theft_is_logged_twice`). NOT PROVEN:
/// that the pairs come in the same order in both logs.
pub open spec fn same_steal(v: ExecutorLog, i: int, victim: WorkerId, t: ExecutorLog, j: int, thief: WorkerId) -> bool {
  &&& 0 <= i < v.len() && 0 <= j < t.len()
  &&& t[j] matches ExecutorEvent::Queue(QueueEvent::StolenFrom { first, rest, victim: from })
        && from == victim && v[i] == ExecutorEvent::Queue(QueueEvent::StolenBy { ids: seq![first] + rest, thief })
}

/// Before event i of the log, tid is in the queue, with n others ahead of it.
pub open spec fn has_ahead(l: ExecutorLog, i: int, tid: TaskId, n: int) -> bool {
  let q = fifo_queue_at(l, i);
  0 <= n < q.len() && q[n] == tid
}

/// What it says: the thief took the tasks ahead of ours, but not ours. Then fewer are ahead of ours, in the same queue. Why: a
/// thief takes at least one.
pub proof fn others_were_stolen(v: ExecutorLog, i: int, tid: TaskId, n: int)
  requires
    0 <= i < v.len(),
    stolen_were_first(v, i),
    has_ahead(v, i, tid, n),
    n >= stolen_ids(v[i]).len(),
  ensures
    has_ahead(v, i + 1, tid, n - stolen_ids(v[i]).len()),
{
}

/// The tasks of a steal, as the log of the victim's queue names them.
pub open spec fn stolen_ids(e: ExecutorEvent) -> Seq<TaskId> {
  match e {
    ExecutorEvent::Queue(QueueEvent::StolenBy { ids, .. }) => ids,
    _ => Seq::empty(),
  }
}

/// What it says: ours was stolen, with n others ahead of it. If n is 0, the thief's next event is the poll of ours. Else
/// ours is in the thief's queue, with n - 1 ahead of it. Why: the thief polls the first stolen task at once, and it never joins that
/// queue. The others go before all that is there, in their old order.
pub proof fn ours_was_stolen(
  v: ExecutorLog, i: int, victim: WorkerId, t: ExecutorLog, j: int, thief: WorkerId, tid: TaskId, n: int,
)
  requires
    same_steal(v, i, victim, t, j, thief),
    stolen_were_first(v, i),
    has_ahead(v, i, tid, n),
    n < stolen_ids(v[i]).len(),
  ensures
    n == 0 ==> just_stolen(t, j + 1, tid),
    n >= 1 ==> has_ahead(t, j + 1, tid, n - 1),
{
  let ids = stolen_ids(v[i]);
  assert(ids[n] == tid);
  if n >= 1 {
    let rest = t[j]->Queue_0->StolenFrom_rest;
    assert(ids[n] == rest[n - 1]);
    assert(fifo_queue_at(t, j + 1) == rest + fifo_queue_at(t, j));
  }
}

/// What it says: the same, once the thief has polled the first stolen task. Either that was ours, or ours is still in the thief's queue, with
/// n - 1 ahead of it. So the poll of the first one counts as the one fewer, and is not lost. Why: this poll takes nothing out of the queue.
pub proof fn after_the_first_poll(
  v: ExecutorLog, i: int, victim: WorkerId, t: ExecutorLog, j: int, thief: WorkerId, tid: TaskId, n: int,
)
  requires
    same_steal(v, i, victim, t, j, thief),
    stolen_were_first(v, i),
    first_stolen_is_polled(t, j),
    j + 1 < t.len(),
    has_ahead(v, i, tid, n),
    n < stolen_ids(v[i]).len(),
  ensures
    n == 0 ==> is_poll_task_for_id_at(t, j + 1, tid),
    n >= 1 ==> has_ahead(t, j + 2, tid, n - 1),
{
  ours_was_stolen(v, i, victim, t, j, thief, tid, n);
  let q = fifo_queue_at(t, j + 1);
  assert(fifo_queue_at(t, j + 2) == drop_n(q, 0));
  assert(drop_n(q, 0) =~= q);
}

// === Small cases ===

/// Tasks 1, 2, 3 wait, and 9 has just joined the thief's queue. The thief takes 1 and 2. Then 2 was second and is first at the thief, before
/// 9, and 3 was third and is first at the victim.
proof fn two_of_three_are_stolen()
  ensures
    ({
      let join = |id: TaskId| ExecutorEvent::Queue(QueueEvent::Joined(Joined { id, how: How::Spawned }));
      let v = seq![join(1), join(2), join(3), ExecutorEvent::Queue(QueueEvent::StolenBy { ids: seq![1, 2], thief: 5 })];
      let t = seq![join(9), ExecutorEvent::Queue(QueueEvent::StolenFrom { first: 1, rest: seq![2], victim: 4 })];
      &&& same_steal(v, 3, 4, t, 1, 5) && stolen_were_first(v, 3)
      &&& fifo_queue_at(v, 3) == seq![1, 2, 3] && fifo_queue_at(v, 4) == seq![3]
      &&& fifo_queue_at(t, 2) == seq![2, 9]
    }),
{
  reveal_with_fuel(fifo_queue_at, 5);
  let join = |id: TaskId| ExecutorEvent::Queue(QueueEvent::Joined(Joined { id, how: How::Spawned }));
  let v = seq![join(1), join(2), join(3), ExecutorEvent::Queue(QueueEvent::StolenBy { ids: seq![1, 2], thief: 5 })];
  let t = seq![join(9), ExecutorEvent::Queue(QueueEvent::StolenFrom { first: 1, rest: seq![2], victim: 4 })];
  assert(seq![1 as TaskId] + seq![2 as TaskId] =~= seq![1 as TaskId, 2 as TaskId]);
  assert(fifo_queue_at(v, 3) =~= seq![1, 2, 3]);
  assert(seq![1, 2] =~= fifo_queue_at(v, 3).subrange(0, 2));
  assert(fifo_queue_at(v, 4) =~= seq![3]);
  assert(fifo_queue_at(t, 1) =~= seq![9]);
  assert(fifo_queue_at(t, 2) =~= seq![2, 9]);
}

}
