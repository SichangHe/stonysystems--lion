use vstd::prelude::*;
use crate::composed::spec::runtime::*;
use crate::composed::spec::types::TaskId;
use crate::executor::executor_module_spec;
use crate::executor::invariants::executor_inv;
use crate::executor::invariants::fifo_task_selection::*;
use crate::executor::invariants::valid_task_polling::tid_returned_ready_before;
use crate::executor::proof::local_wait::*;
use crate::executor::spec::events::*;
use crate::executor::spec::log::{Log as ExecutorLog, *};
use crate::framework::module_spec::progress_n;

// The place of a task in one queue. All lemmas speak of the logs of one worker, so they hold wherever a wake sends the
// task: they start when the task is in this queue.
//
// Lines like `assert(l[i] == l[i])` say nothing new. They only point the solver to entry i of the log.

verus! {

// === The two logs of a queue ===

/// What it says: if one log of the queue is the start of another, so are the lists of tasks that joined.
/// Why: later events only add at the end.
proof fn joined_ids_prefix(a: Seq<QueueEvent>, b: Seq<QueueEvent>)
  requires
    a.is_prefix_of(b),
  ensures
    joined_ids(a).is_prefix_of(joined_ids(b)),
  decreases b.len(),
{
  if a.len() == b.len() {
    assert(a =~= b);
  } else {
    assert(a.is_prefix_of(b.drop_last()));
    joined_ids_prefix(a, b.drop_last());
  }
}

/// What it says: the number of stolen tasks never gets smaller. Why: later events only add at the end.
proof fn stolen_prefix(a: Seq<QueueEvent>, b: Seq<QueueEvent>)
  requires
    a.is_prefix_of(b),
  ensures
    n_stolen(a) <= n_stolen(b),
  decreases b.len(),
{
  if a.len() == b.len() {
    assert(a =~= b);
  } else {
    assert(a.is_prefix_of(b.drop_last()));
    stolen_prefix(a, b.drop_last());
  }
}

/// What it says: a log without `Stolen` counts none. Why: event by event.
pub proof fn nothing_stolen(q: Seq<QueueEvent>)
  requires
    forall |i: int| 0 <= i < q.len() ==> !(#[trigger] q[i] is Stolen),
  ensures
    n_stolen(q) == 0,
  decreases q.len(),
{
  if q.len() > 0 {
    assert(!(q[q.len() - 1] is Stolen));
    assert forall |i: int| 0 <= i < q.len() - 1 implies !(#[trigger] q.drop_last()[i] is Stolen) by { assert(!(q[i] is Stolen)); }
    nothing_stolen(q.drop_last());
  }
}

/// How many entries are gone from the front, by the worker's log: its polls used them up, or thieves took them.
spec fn n_gone(l: ExecutorLog) -> nat {
  n_taken(l) + n_stolen(copied(l))
}

/// What it says: what the worker had copied earlier is the start of what it has copied later. Why: it only adds at the end.
proof fn copied_prefix(l: ExecutorLog, i: int, j: int)
  requires
    0 <= i <= j <= l.len(),
  ensures
    copied(l.take(i)).is_prefix_of(copied(l.take(j))),
  decreases j,
{
  if i < j {
    copied_prefix(l, i, j - 1);
    assert(l.take(j).drop_last() =~= l.take(j - 1));
  }
}

/// What it says: the number of entries that the polls used up never gets smaller. Why: each poll only adds to it.
proof fn not_taken_back(l: ExecutorLog, i: int, j: int)
  requires
    0 <= i <= j <= l.len(),
  ensures
    n_taken(l.take(i)) <= n_taken(l.take(j)),
  decreases j,
{
  if i < j {
    not_taken_back(l, i, j - 1);
    assert(l.take(j).drop_last() =~= l.take(j - 1));
  }
}

/// What it says: the event at i names the first task in the queue. Why: it is one of the rules of the worker's log.
proof fn steal_ok_from_inv(l: ExecutorLog, i: int, per_tick: nat)
  requires
    executor_inv(l, per_tick),
    is_stolen_at(l, i),
  ensures
    stolen_was_first(l, i),
{
  let rule = thieves_take_the_first();
  assert((rule.acceptance)(l, i));
  assert((rule.validity)(l, i));
}

/// What it says: the queue as the worker's log has it is what the worker copied, without what its polls used up and what thieves took.
/// Why: event by event. A copy of `Joined` adds one at the back, a copy of `Stolen` takes the first, and a poll takes some from the front.
proof fn fifo_is_copy_without_taken(l: ExecutorLog, per_tick: nat, i: int)
  requires
    executor_inv(l, per_tick),
    0 <= i <= l.len(),
  ensures
    n_gone(l.take(i)) <= joined_ids(copied(l.take(i))).len(),
    fifo_queue_at(l, i) == drop_n(joined_ids(copied(l.take(i))), n_gone(l.take(i))),
  decreases i,
{
  if i == 0 {
    assert(l.take(0) =~= Seq::empty());
    assert(copied(l.take(0)) =~= Seq::empty());
  } else {
    fifo_is_copy_without_taken(l, per_tick, i - 1);
    let e = l[i - 1];
    let (c, c2) = (copied(l.take(i - 1)), copied(l.take(i)));
    assert(l.take(i).drop_last() =~= l.take(i - 1));
    assert(l.take(i).last() == e);
    if is_poll_task(e) {
      poll_ok_from_inv(l, i - 1, per_tick);
    } else if is_news(e) {
      assert(c2.drop_last() =~= c);
      assert(c2.last() == e->Queue_0);
      if is_stolen(e) { steal_ok_from_inv(l, i - 1, per_tick); }
    }
    assert(fifo_queue_at(l, i) =~= drop_n(joined_ids(c2), n_gone(l.take(i))));
  }
}

/// What it says: a steal that is not in the queue's log is not in the worker's. Why: the worker only copies.
pub proof fn copy_has_no_steal(l: WorkerLogs, tid: TaskId)
  requires
    copy_is_right(l),
    !l.queue.contains(QueueEvent::Stolen(tid)),
  ensures
    never_stolen(l.worker, tid),
{
  let steal = QueueEvent::Stolen(tid);
  if exists |i: int| 0 <= i < l.worker.len() && #[trigger] l.worker[i] == ExecutorEvent::Queue(steal) {
    let i = choose |i: int| 0 <= i < l.worker.len() && #[trigger] l.worker[i] == ExecutorEvent::Queue(steal);
    let (c, c2) = (copied(l.worker.take(i)), copied(l.worker.take(i + 1)));
    assert(l.worker.take(i + 1).drop_last() =~= l.worker.take(i));
    copied_prefix(l.worker, i + 1, l.worker.len() as int);
    assert(l.worker.take(l.worker.len() as int) =~= l.worker);
    assert(c2[c.len() as int] == steal);
    assert(l.queue[c.len() as int] == steal);
  }
}

// === An entry stays until its task is polled ===

/// What it says: `all` is what joined, and the entry at `a` is of tid. The polls up to `end` do not use it up if none of them
/// polls tid and no thief takes it. Why: a poll uses up the entry of the task that it polls, and before it only entries of finished
/// tasks. A thief takes the first entry.
proof fn entry_stays(l: ExecutorLog, per_tick: nat, all: Seq<TaskId>, a: int, tid: TaskId, start: int, end: int)
  requires
    executor_inv(l, per_tick),
    0 <= start <= end <= l.len(),
    joined_ids(copied(l)).is_prefix_of(all),
    0 <= a < all.len() && all[a] == tid,
    n_gone(l.take(start)) <= a,
    never_stolen(l, tid),
    !tid_returned_ready_before(l, end, tid),
    forall |i: int| start <= i < end ==> !#[trigger] is_poll_task_for_id_at(l, i, tid),
  ensures
    n_gone(l.take(end)) <= a,
  decreases end - start,
{
  if start < end {
    let i = end - 1;
    entry_stays(l, per_tick, all, a, tid, start, i);
    assert(l.take(end).drop_last() =~= l.take(i));
    assert(l.take(end).last() == l[i]);
    if is_news(l[i]) { assert(copied(l.take(end)).drop_last() =~= copied(l.take(i))); }
    let n = n_gone(l.take(i));
    let q = fifo_queue_at(l, i);
    fifo_is_copy_without_taken(l, per_tick, i);
    if is_stolen(l[i]) {
      steal_ok_from_inv(l, i, per_tick);
      if n == a {
        let seen = joined_ids(copied(l.take(i)));
        copied_prefix(l, i, l.len() as int);
        assert(l.take(l.len() as int) =~= l);
        joined_ids_prefix(copied(l.take(i)), copied(l));
        assert(seen[a] == all[a]);
        assert(q[0] == tid);
        assert(false);
      }
    } else if is_poll_task(l[i]) {
      let c = get_poll_consumed(l[i]);
      poll_ok_from_inv(l, i, per_tick);
      if n + c > a {
        let seen = joined_ids(copied(l.take(i)));
        copied_prefix(l, i, l.len() as int);
        assert(l.take(l.len() as int) =~= l);
        joined_ids_prefix(copied(l.take(i)), copied(l));
        assert(seen[a] == all[a]);
        assert(q[a - n] == tid);
        assert(!is_poll_task_for_id_at(l, i, tid));
        assert(!tid_returned_ready_before(l, i, tid));
        assert(false);
      }
    }
  }
}

/// What it says: one tick later, tid has been polled, or the worker sees it in its queue, no further back than before.
/// If thieves took tasks before it, it is further forward.
/// Why: in each tick the worker copies all that was in the queue's log, and the entry of tid stays until its poll.
pub proof fn keeps_its_place(l: WorkerLogs, l2: WorkerLogs, per_tick: nat, tid: TaskId, k: nat) -> (now: nat)
  requires
    executor_inv(l2.worker, per_tick),
    copy_is_right(l),
    copy_is_right(l2),
    l.worker.is_prefix_of(l2.worker),
    l.queue.is_prefix_of(copied(l2.worker)),
    k < waiting(l).len() && waiting(l)[k as int] == tid,
    !tid_returned_ready_before(l.worker, l.worker.len() as int, tid),
    never_stolen(l2.worker, tid),
  ensures
    has_poll_task_for_id_after(l2.worker, tid, l.worker.len() as int) || {
      let q = fifo_queue_at(l2.worker, l2.worker.len() as int);
      &&& now <= k && now < q.len() && q[now as int] == tid
      &&& !tid_returned_ready_before(l2.worker, l2.worker.len() as int, tid)
    },
{
  let (start, end) = (l.worker.len() as int, l2.worker.len() as int);
  if has_poll_task_for_id_after(l2.worker, tid, start) {
    0
  } else {
    let all = joined_ids(copied(l2.worker));
    let before = n_taken(l.worker) + n_stolen(l.queue);
    let a = before + k;
    joined_ids_prefix(l.queue, copied(l2.worker));
    assert(joined_ids(l.queue)[a as int] == tid);
    assert(all[a as int] == tid);
    assert(l2.worker.take(start) =~= l.worker);
    assert(l2.worker.take(end) =~= l2.worker);
    returned_ready_prefix(l.worker, l2.worker, start, tid);
    not_finished_extends(l2.worker, tid, start, end);
    copied_prefix(l2.worker, start, end);
    assert(copied(l.worker).len() <= l.queue.len());
    assert(copied(l.worker).is_prefix_of(l.queue));
    stolen_prefix(copied(l.worker), l.queue);
    stolen_prefix(l.queue, copied(l2.worker));
    entry_stays(l2.worker, per_tick, all, a as int, tid, start, end);
    fifo_is_copy_without_taken(l2.worker, per_tick, end);
    not_taken_back(l2.worker, start, end);
    assert(before <= n_gone(l2.worker));
    assert(fifo_queue_at(l2.worker, end)[a - n_gone(l2.worker)] == all[a as int]);
    (a - n_gone(l2.worker)) as nat
  }
}

/// What it says: a task with k others before it is polled after so many ticks, whatever joins meanwhile, and whatever others are
/// stolen. Why: one tick until the worker sees it for sure, and then `local_wait`, as each tick polls the first `per_tick` tasks in line.
pub proof fn waiting_task_is_polled_in_time(
  l: WorkerLogs, l2: WorkerLogs, later: ExecutorLog, per_tick: nat, tid: TaskId, k: nat, n: nat,
)
  requires
    per_tick >= 1,
    executor_inv(l2.worker, per_tick),
    copy_is_right(l),
    copy_is_right(l2),
    never_stolen(later, tid),
    l.worker.is_prefix_of(l2.worker),
    l.queue.is_prefix_of(copied(l2.worker)),
    k < waiting(l).len() && waiting(l)[k as int] == tid,
    !tid_returned_ready_before(l.worker, l.worker.len() as int, tid),
    n >= local_wait(k, per_tick),
    progress_n(executor_module_spec(per_tick).progress, l2.worker, later, n),
  ensures
    has_poll_task_for_id_after(later, tid, l.worker.len() as int),
{
  crate::executor::proof::progress::progress_n_implies_prefix(l2.worker, later, n, per_tick);
  assert(later.take(l2.worker.len() as int) =~= l2.worker);
  assert forall |i: int| 0 <= i < l2.worker.len() implies #[trigger] l2.worker[i] != ExecutorEvent::Queue(QueueEvent::Stolen(tid)) by {
    assert(later[i] == l2.worker[i]);
  }
  let now = keeps_its_place(l, l2, per_tick, tid, k);
  if has_poll_task_for_id_after(l2.worker, tid, l.worker.len() as int) {
    let i = choose |i: int| #![trigger l2.worker[i]]
      l.worker.len() <= i < l2.worker.len() && is_poll_task_for_id_at(l2.worker, i, tid);
    assert(later[i] == l2.worker[i]);
  } else {
    waiting_task_is_polled(l2.worker, later, tid, now, k, n, per_tick);
    let i = choose |i: int| #![trigger later[i]]
      l2.worker.len() <= i < later.len() && is_poll_task_for_id_at(later, i, tid);
    assert(is_poll_task_for_id_at(later, i, tid));
  }
}

/// The rule `stolen_was_first`, for the steals that the worker has not seen yet. PLANNED, like the event.
pub open spec fn unseen_steals_took_the_first(l: WorkerLogs) -> bool {
  forall |i: int| copied(l.worker).len() <= i < l.queue.len() && #[trigger] l.queue[i] is Stolen ==> {
    let q = waiting(WorkerLogs { queue: l.queue.take(i), ..l });
    q.len() > 0 && l.queue[i] == QueueEvent::Stolen(q[0])
  }
}

/// What it says: steals that the worker has not seen yet leave the entry at `a` in the queue. Why: each takes the first, and that is not tid.
proof fn unseen_steals_leave_it(l: WorkerLogs, a: int, tid: TaskId, i: int)
  requires
    copied(l.worker).len() <= i <= l.queue.len(),
    copy_is_right(l),
    unseen_steals_took_the_first(l),
    !l.queue.contains(QueueEvent::Stolen(tid)),
    0 <= a < joined_ids(l.queue).len() && joined_ids(l.queue)[a] == tid,
    n_gone(l.worker) <= a,
  ensures
    n_taken(l.worker) + n_stolen(l.queue.take(i)) <= a,
  decreases i,
{
  if i == copied(l.worker).len() {
    assert(l.queue.take(i) =~= copied(l.worker));
  } else {
    unseen_steals_leave_it(l, a, tid, i - 1);
    let before = l.queue.take(i - 1);
    assert(l.queue.take(i).drop_last() =~= before);
    let e = l.queue[i - 1];
    assert(l.queue.contains(e));
    joined_ids_prefix(before, l.queue);
    let n = n_taken(l.worker) + n_stolen(before);
    if e is Stolen && n == a {
      assert(waiting(WorkerLogs { queue: before, ..l })[0] == joined_ids(before)[n as int]);
    }
  }
}

/// What it says: a task that joined at j is in the queue, or it was polled after any place i of the worker's log that comes before
/// the copy of j. Why: its entry stays until its poll, as no thief takes it. Used in `every_task_finishes.rs`, for the start of the theorem.
pub proof fn joined_task_waits_or_was_polled(l: WorkerLogs, per_tick: nat, tid: TaskId, i: int, j: int)
  requires
    executor_inv(l.worker, per_tick),
    copy_is_right(l),
    0 <= i <= l.worker.len(),
    copied(l.worker.take(i)).len() <= j < l.queue.len(),
    l.queue[j] is Joined && l.queue[j]->Joined_0.id == tid,
    unseen_steals_took_the_first(l),
    !l.queue.contains(QueueEvent::Stolen(tid)),
    !tid_returned_ready_before(l.worker, l.worker.len() as int, tid),
  ensures
    waiting(l).contains(tid) || has_poll_task_for_id_after(l.worker, tid, i),
{
  hide(executor_inv);
  let len = l.worker.len() as int;
  if !has_poll_task_for_id_after(l.worker, tid, i) {
    let all = joined_ids(l.queue);
    let a = joined_ids(l.queue.take(j)).len() as int;
    assert(l.queue.take(j + 1).drop_last() =~= l.queue.take(j));
    joined_ids_prefix(l.queue.take(j + 1), l.queue);
    assert(joined_ids(l.queue.take(j + 1))[a] == tid);
    assert(all[a] == tid);
    copied_prefix(l.worker, i, len);
    assert(l.worker.take(len) =~= l.worker);
    assert(copied(l.worker.take(i)).is_prefix_of(l.queue.take(j)));
    joined_ids_prefix(copied(l.worker.take(i)), l.queue.take(j));
    fifo_is_copy_without_taken(l.worker, per_tick, i);
    joined_ids_prefix(copied(l.worker), l.queue);
    stolen_prefix(copied(l.worker.take(i)), l.queue.take(j));
    copy_has_no_steal(l, tid);
    assert(l.worker.take(len) =~= l.worker);
    entry_stays(l.worker, per_tick, all, a, tid, i, len);
    unseen_steals_leave_it(l, a, tid, l.queue.len() as int);
    assert(l.queue.take(l.queue.len() as int) =~= l.queue);
    let n = n_taken(l.worker) + n_stolen(l.queue);
    assert(waiting(l)[a - n] == tid);
  }
}

}
