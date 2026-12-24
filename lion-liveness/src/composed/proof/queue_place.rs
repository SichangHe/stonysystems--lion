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
// task: they start when the log of this queue names it.

verus! {

// === The two logs of a queue ===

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

/// The queue as the worker's log has it: what it copied, without what its polls used up.
proof fn fifo_is_copy_without_taken(l: ExecutorLog, per_tick: nat, i: int)
  requires
    executor_inv(l, per_tick),
    0 <= i <= l.len(),
  ensures
    n_taken(l.take(i)) <= joined_ids(copied(l.take(i))).len(),
    fifo_queue_at(l, i) == drop_n(joined_ids(copied(l.take(i))), n_taken(l.take(i))),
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
    }
    assert(fifo_queue_at(l, i) =~= drop_n(joined_ids(c2), n_taken(l.take(i))));
  }
}

/// All that the worker sees in its queue is in the queue, at the same places. More may have joined since.
pub proof fn worker_sees_front_of_queue(l: WorkerLogs, per_tick: nat)
  requires
    executor_inv(l.worker, per_tick),
    copy_is_right(l),
  ensures
    fifo_queue_at(l.worker, l.worker.len() as int).is_prefix_of(waiting(l)),
{
  assert(l.worker.take(l.worker.len() as int) =~= l.worker);
  fifo_is_copy_without_taken(l.worker, per_tick, l.worker.len() as int);
  joined_ids_prefix(copied(l.worker), l.queue);
}

// === An entry stays until its task is polled ===

/// `all` is what joined, and the entry at `a` is of tid. The polls up to `end` do not use it up if none of them polls tid.
proof fn entry_stays(l: ExecutorLog, per_tick: nat, all: Seq<TaskId>, a: int, tid: TaskId, start: int, end: int)
  requires
    executor_inv(l, per_tick),
    0 <= start <= end <= l.len(),
    joined_ids(copied(l)).is_prefix_of(all),
    0 <= a < all.len() && all[a] == tid,
    n_taken(l.take(start)) <= a,
    !tid_returned_ready_before(l, end, tid),
    forall |i: int| start <= i < end ==> !#[trigger] is_poll_task_for_id_at(l, i, tid),
  ensures
    n_taken(l.take(end)) <= a,
  decreases end - start,
{
  if start < end {
    let i = end - 1;
    entry_stays(l, per_tick, all, a, tid, start, i);
    assert(l.take(end).drop_last() =~= l.take(i));
    assert(l.take(end).last() == l[i]);
    if is_poll_task(l[i]) {
      let (n, c) = (n_taken(l.take(i)), get_poll_consumed(l[i]));
      let q = fifo_queue_at(l, i);
      poll_ok_from_inv(l, i, per_tick);
      fifo_is_copy_without_taken(l, per_tick, i);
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

/// One tick later, tid has been polled, or the worker sees it in its queue, no further back than before.
pub proof fn keeps_its_place(l: WorkerLogs, l2: WorkerLogs, per_tick: nat, tid: TaskId, k: nat) -> (now: nat)
  requires
    executor_inv(l2.worker, per_tick),
    copy_is_right(l2),
    l.worker.is_prefix_of(l2.worker),
    l.queue.is_prefix_of(copied(l2.worker)),
    k < waiting(l).len() && waiting(l)[k as int] == tid,
    !tid_returned_ready_before(l.worker, l.worker.len() as int, tid),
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
    let a = n_taken(l.worker) + k;
    joined_ids_prefix(l.queue, copied(l2.worker));
    assert(joined_ids(l.queue)[a as int] == tid);
    assert(all[a as int] == tid);
    assert(l2.worker.take(start) =~= l.worker);
    assert(l2.worker.take(end) =~= l2.worker);
    returned_ready_prefix(l.worker, l2.worker, start, tid);
    not_finished_extends(l2.worker, tid, start, end);
    entry_stays(l2.worker, per_tick, all, a as int, tid, start, end);
    fifo_is_copy_without_taken(l2.worker, per_tick, end);
    let n = n_taken(l.worker);
    not_taken_back(l2.worker, start, end);
    assert(fifo_queue_at(l2.worker, end)[a - n_taken(l2.worker)] == all[a as int]);
    assert(n <= n_taken(l2.worker));
    (a - n_taken(l2.worker)) as nat
  }
}

/// A task with k others before it is polled after so many ticks, whatever joins meanwhile: one tick until the worker sees
/// it for sure, and then `local_wait`.
pub proof fn waiting_task_is_polled_in_time(
  l: WorkerLogs, l2: WorkerLogs, later: ExecutorLog, per_tick: nat, tid: TaskId, k: nat, n: nat,
)
  requires
    per_tick >= 1,
    executor_inv(l2.worker, per_tick),
    copy_is_right(l2),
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

// === From the `Waking` to the queue ===

/// Where the worker's log copied an event, it says at which place the queue's log has it.
pub proof fn copy_names_place(l: WorkerLogs, i: int)
  requires
    copy_is_right(l),
    0 <= i < l.worker.len() && is_news(l.worker[i]),
  ensures
    ({
      let p = copied(l.worker.take(i)).len() as int;
      0 <= p < l.queue.len() && l.queue[p] == l.worker[i]->Queue_0
    }),
{
  let len = l.worker.len() as int;
  assert(l.worker.take(i + 1).drop_last() =~= l.worker.take(i));
  copied_prefix(l.worker, i + 1, len);
  assert(l.worker.take(len) =~= l.worker);
  let p = copied(l.worker.take(i)).len() as int;
  assert(copied(l.worker.take(i + 1))[p] == l.worker[i]->Queue_0);
}

/// A task that joined at j is in the queue, or it was polled after any place i of the worker's log that comes before
/// the copy of j.
pub proof fn joined_task_waits_or_was_polled(l: WorkerLogs, per_tick: nat, tid: TaskId, i: int, j: int)
  requires
    executor_inv(l.worker, per_tick),
    copy_is_right(l),
    0 <= i <= l.worker.len(),
    copied(l.worker.take(i)).len() <= j < l.queue.len(),
    l.queue[j] is Joined && l.queue[j]->Joined_0.id == tid,
    !tid_returned_ready_before(l.worker, l.worker.len() as int, tid),
  ensures
    waiting(l).contains(tid) || has_poll_task_for_id_after(l.worker, tid, i),
{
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
    entry_stays(l.worker, per_tick, all, a, tid, i, len);
    let n = n_taken(l.worker);
    assert(waiting(l)[a - n] == tid);
  }
}

/// The worker's log names a `Waking` of tid at i, and it is no longer on its way. So it waits in the queue, or was polled.
pub proof fn woken_task_waits_or_was_polled(l: WorkerLogs, per_tick: nat, tid: TaskId, i: int)
  requires
    executor_inv(l.worker, per_tick),
    copy_is_right(l),
    is_waking_at(l.worker, i, tid),
    !on_its_way_since(l.queue, copied(l.worker.take(i)).len() as int, tid),
    !tid_returned_ready_before(l.worker, l.worker.len() as int, tid),
  ensures
    waiting(l).contains(tid) || has_poll_task_for_id_after(l.worker, tid, i),
{
  copy_names_place(l, i);
  let p = copied(l.worker.take(i)).len() as int;
  let j = choose |j: int| j > p && #[trigger] joins_woken_at(l.queue, j, tid);
  joined_task_waits_or_was_polled(l, per_tick, tid, i, j);
}

}
