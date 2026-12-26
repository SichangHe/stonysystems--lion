use vstd::prelude::*;
use crate::composed::spec::runtime::*;
use crate::composed::spec::types::TaskId;
use crate::executor::{executor_progress, is_complete_tick_cycle};
use crate::executor::invariants::executor_inv;
use crate::executor::invariants::fifo_task_selection::*;
use crate::executor::invariants::valid_task_polling::tid_returned_ready_before;
use crate::executor::proof::{local_wait::*, progress::*};
use crate::executor::spec::events::*;
use crate::executor::spec::log::{Log as ExecutorLog, *};

// The place of a task in one queue. All lemmas speak of the logs of one worker, so they hold wherever a wake sends the
// task: they start when the task is in this queue.
//
// The worker's own log tells what it saw. `looked` adds what is new in its queue, so that log tells what the queue is now.
//
// Lines like `assert(l[i] == l[i])` say nothing new. They only point the solver to entry i of the log.

verus! {

// === The two logs of a queue ===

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

/// What it says: the worker copied event m of the queue at some place i of its log. Why: its copy grows one by one.
proof fn where_copied(l: ExecutorLog, m: int) -> (i: int)
  requires
    0 <= m < copied(l).len(),
  ensures
    0 <= i < l.len(),
    l[i] == ExecutorEvent::Queue(copied(l)[m]),
    copied(l.take(i)).len() == m,
  decreases l.len(),
{
  let last = l.len() - 1;
  if is_news(l.last()) && m == copied(l).len() - 1 {
    assert(l.take(last) =~= l.drop_last());
    last
  } else {
    let i = where_copied(l.drop_last(), m);
    assert(l.drop_last().take(i) =~= l.take(i));
    i
  }
}

/// What it says: with a look, the worker's log has all of the queue's log. Why: the copy was the start of it, and the look adds the rest.
proof fn a_look_copies_all(l: WorkerLogs)
  requires
    copy_is_right(l),
    no_look_in(l.queue),
  ensures
    copied(looked(l)) == l.queue,
    l.worker == looked(l).take(l.worker.len() as int),
{
  let c = copied(l.worker).len() as int;
  let news = l.queue.skip(c);
  copied_with_news(l.worker, news);
  assert(looked(l).take(l.worker.len() as int) =~= l.worker);
  assert(copied(l.worker) + news =~= l.queue);
}

proof fn copied_with_news(l: ExecutorLog, news: Seq<QueueEvent>)
  requires
    no_look_in(news),
  ensures
    copied(l + news.map_values(|e: QueueEvent| ExecutorEvent::Queue(e))) == copied(l) + news,
  decreases news.len(),
{
  let f = |e: QueueEvent| ExecutorEvent::Queue(e);
  let all = l + news.map_values(f);
  if news.len() == 0 {
    assert(all =~= l);
    assert(copied(l) + news =~= copied(l));
  } else {
    assert(all.drop_last() =~= l + news.drop_last().map_values(f));
    assert(all.last() == ExecutorEvent::Queue(news[news.len() - 1]));
    copied_with_news(l, news.drop_last());
    assert(copied(all) =~= copied(l) + news);
  }
}

/// What it says: what is new in the queue changes nothing about which tasks have finished, and keeps to the rules. Why: news have no polls.
proof fn a_look_keeps_the_rules(l: WorkerLogs, per_tick: nat, tid: TaskId)
  requires
    executor_inv(l.worker, per_tick),
    news_ok(l),
  ensures
    queue_rules(looked(l)),
    !tid_returned_ready_before(l.worker, l.worker.len() as int, tid)
      ==> !tid_returned_ready_before(looked(l), looked(l).len() as int, tid),
    forall |i: int| #[trigger] is_poll_task_at(looked(l), i) ==> i < l.worker.len(),
{
  let (w, all) = (l.worker, looked(l));
  let n = w.len() as int;
  assert(w =~= all.subrange(0, n));
  queue_rules_from_inv(w, per_tick);
  assert forall |i: int| #[trigger] is_poll_task_at(all, i) implies i < n by { assert(all[i] == all[i]); }
  assert forall |i: int| #[trigger] is_poll_task_at(all, i) implies
    poll_ok_at(all, i, get_poll_task_id(all[i]), get_poll_consumed(all[i])) by {
    assert(all[i] == w[i]);
    assert(is_poll_task_at(w, i));
    poll_ok_prefix(w, all, i, get_poll_task_id(w[i]), get_poll_consumed(w[i]));
  }
  assert forall |i: int| #[trigger] is_stolen_at(all, i) implies stolen_were_first(all, i) by {
    if i < n {
      assert(all[i] == w[i]);
      assert(is_stolen_at(w, i));
      fifo_queue_prefix_preserved(w, all, i);
    }
  }
  if !tid_returned_ready_before(w, n, tid) {
    returned_ready_prefix(w, all, n, tid);
    not_finished_extends(all, tid, n, all.len() as int);
  }
}

/// What it says: a steal that is not in the queue's log is not in the worker's. Why: the worker only copies.
pub proof fn nobody_stole_it(l: ExecutorLog, q: Seq<QueueEvent>, tid: TaskId)
  requires
    copied(l).is_prefix_of(q),
    nobody_steals(q, tid),
  ensures
    never_stolen(l, tid),
{
  assert forall |i: int| 0 <= i < l.len() implies !#[trigger] loses(l[i], tid) by {
    if is_news(l[i]) {
      let c = copied(l.take(i)).len() as int;
      assert(l.take(i + 1).drop_last() =~= l.take(i));
      copied_prefix(l, i + 1, l.len() as int);
      assert(l.take(l.len() as int) =~= l);
      assert(copied(l.take(i + 1))[c] == q[c]);
    }
  }
}

/// What it says: if the worker has seen all, the queue is what its log says. For the examples.
pub proof fn nothing_is_new(l: WorkerLogs)
  requires
    copied(l.worker) == l.queue,
  ensures
    waiting(l) == fifo_queue_at(l.worker, l.worker.len() as int),
    news_ok(l),
{
  assert(looked(l) =~= l.worker);
}

/// What it says: if the worker has seen all but one task that joined, the queue has that task at its back. For the examples.
pub proof fn one_task_is_new(l: WorkerLogs, j: Joined)
  requires
    l.queue == copied(l.worker).push(QueueEvent::Joined(j)),
  ensures
    waiting(l) == fifo_queue_at(l.worker, l.worker.len() as int).push(j.id),
    news_ok(l),
{
  let e = ExecutorEvent::Queue(QueueEvent::Joined(j));
  assert(looked(l) =~= l.worker.push(e));
  assert(l.worker =~= looked(l).subrange(0, l.worker.len() as int));
  fifo_queue_prefix_preserved(l.worker, looked(l), l.worker.len() as int);
}

// === The worker sees the task ===

/// What it says: a task that is in the queue at end was there at start, or it joined in between. Why: event by event.
proof fn it_was_there_or_joined(l: ExecutorLog, tid: TaskId, start: int, end: int) -> (i: int)
  requires
    0 <= start <= end <= l.len(),
    fifo_queue_at(l, end).contains(tid),
    forall |i: int| start <= i < end ==> !#[trigger] is_theft_at(l, i),
  ensures
    i == start && fifo_queue_at(l, start).contains(tid) || start < i <= end && joins(l[i - 1], tid),
  decreases end - start,
{
  if start == end || joins(l[end - 1], tid) {
    end
  } else {
    let (q, q2) = (fifo_queue_at(l, end - 1), fifo_queue_at(l, end));
    let k = q2.index_of(tid);
    assert(!is_theft_at(l, end - 1));
    assert(q.contains(tid)) by {
      match l[end - 1] {
        ExecutorEvent::Outbound(OutboundCall::PollTask { consumed, .. }) => { assert(q[k + consumed] == tid); },
        ExecutorEvent::Queue(QueueEvent::StolenBy { ids, .. }) => { assert(q[k + ids.len()] == tid); },
        _ => { assert(q[k] == tid); },
      }
    }
    it_was_there_or_joined(l, tid, start, end - 1)
  }
}

/// What it says: one tick later, tid has been polled, or the worker sees it in its queue. Why: in each tick the worker copies all that was
/// in the queue's log, and tid stays until its poll.
pub proof fn the_worker_sees_it(l: WorkerLogs, l2: WorkerLogs, per_tick: nat, tid: TaskId)
  requires
    executor_inv(l.worker, per_tick),
    executor_inv(l2.worker, per_tick),
    news_ok(l),
    copy_is_right(l),
    copy_is_right(l2),
    no_look_in(l.queue),
    l.worker.is_prefix_of(l2.worker),
    l.queue.is_prefix_of(copied(l2.worker)),
    nobody_steals(l2.queue, tid),
    waiting(l).contains(tid),
    !tid_returned_ready_before(l.worker, l.worker.len() as int, tid),
  ensures
    has_poll_task_for_id_after(l2.worker, tid, l.worker.len() as int)
      || tid_in_fifo_queue_at(l2.worker, l2.worker.len() as int, tid),
{
  hide(executor_inv);
  let (w, w2, all) = (l.worker, l2.worker, looked(l));
  let n = w.len() as int;
  if !has_poll_task_for_id_after(w2, tid, n) {
    let i = it_was_there_or_joined(all, tid, n, all.len() as int);
    assert(w =~= w2.subrange(0, n));
    assert(w =~= all.subrange(0, n));
    // `from`: where the worker sees it first in its longer log.
    let from = if i == n {
      fifo_queue_prefix_preserved(w, all, n);
      fifo_queue_prefix_preserved(w, w2, n);
      let q = fifo_queue_at(w2, n);
      assert(q[q.index_of(tid)] == tid);
      n
    } else {
      let m = copied(w).len() + i - 1 - n;
      assert(all[i - 1] == ExecutorEvent::Queue(l.queue[m]));
      let j = where_copied(w2, m);
      assert(w2.take(n) =~= w);
      if j < n { copied_prefix(w2, j, n); assert(w2.take(j + 1).drop_last() =~= w2.take(j)); copied_prefix(w2, j + 1, n); }
      assert(j >= n);
      joining_adds_tid_to_queue(w2, tid, j);
      j + 1
    };
    returned_ready_prefix(w, w2, n, tid);
    not_finished_extends(w2, tid, n, from);
    queue_rules_from_inv(w2, per_tick);
    nobody_stole_it(w2, l2.queue, tid);
    tid_survives_or_polled_in_range(w2, tid, from, w2.len() as int);
    if exists |i: int| from <= i < w2.len() && is_poll_task_for_id_at(w2, i, tid) {
      let i = choose |i: int| from <= i < w2.len() && is_poll_task_for_id_at(w2, i, tid);
      assert(w2[i] == w2[i]);
    }
  }
}

// === How far it moves ===

/// How far all events of a log together move back a task that waits.
pub open spec fn moved(l: ExecutorLog) -> int
  decreases l.len(),
{
  if l.len() == 0 { 0 } else { moved(l.drop_last()) + moves_back(l.last()) }
}

/// The same for the queue's log. It has no polls.
spec fn moved_by_others(q: Seq<QueueEvent>) -> int
  decreases q.len(),
{
  if q.len() == 0 { 0 } else { moved_by_others(q.drop_last()) + moves_back(ExecutorEvent::Queue(q.last())) }
}

/// How many entries the worker's polls used up.
spec fn n_used(l: ExecutorLog) -> int
  decreases l.len(),
{
  if l.len() == 0 { 0 } else { n_used(l.drop_last()) + if is_poll_task(l.last()) { get_poll_consumed(l.last()) as int } else { 0 } }
}

proof fn moved_by_others_and_polls(l: ExecutorLog)
  ensures
    moved(l) == moved_by_others(copied(l)) - n_used(l),
  decreases l.len(),
{
  if l.len() > 0 {
    moved_by_others_and_polls(l.drop_last());
    if is_news(l.last()) { assert(copied(l).drop_last() =~= copied(l.drop_last())); }
  }
}

/// What it says: where tid is at end, if it was at pos at start. Why: event by event.
proof fn place_after_events(l: ExecutorLog, tid: TaskId, start: int, end: int, pos: int)
  requires
    queue_rules(l),
    0 <= start <= end <= l.len(),
    0 <= pos < fifo_queue_at(l, start).len() && fifo_queue_at(l, start)[pos] == tid,
    !tid_returned_ready_before(l, end, tid),
    never_stolen(l, tid),
    forall |i: int| start <= i < end ==> !#[trigger] is_poll_task_for_id_at(l, i, tid),
  ensures
    ({
      let now = pos + moved(l.take(end)) - moved(l.take(start));
      0 <= now < fifo_queue_at(l, end).len() && fifo_queue_at(l, end)[now] == tid
    }),
  decreases end - start,
{
  if start < end {
    let i = end - 1;
    place_after_events(l, tid, start, i, pos);
    assert(l.take(end).drop_last() =~= l.take(i));
    assert(!loses(l[i], tid));
    place_after_event(l, tid, i, pos + moved(l.take(i)) - moved(l.take(start)));
  }
}

/// The worker sees tid at place p of its queue. Then so many others are before it now: thieves may have taken some that the worker
/// still sees.
pub open spec fn n_ahead(l: WorkerLogs, p: int) -> int {
  p + moved(looked(l)) - moved(l.worker)
}

/// What it says: `n_ahead` is the place of tid in the queue as it is now. Why: `place_after_events`, for what is new.
pub proof fn n_ahead_is_its_place(l: WorkerLogs, per_tick: nat, tid: TaskId, p: int)
  requires
    executor_inv(l.worker, per_tick),
    news_ok(l),
    copy_is_right(l),
    no_look_in(l.queue),
    nobody_steals(l.queue, tid),
    !tid_returned_ready_before(l.worker, l.worker.len() as int, tid),
    ({
      let q = fifo_queue_at(l.worker, l.worker.len() as int);
      0 <= p < q.len() && q[p] == tid
    }),
  ensures
    0 <= n_ahead(l, p) < waiting(l).len(),
    waiting(l)[n_ahead(l, p)] == tid,
{
  let (w, all) = (l.worker, looked(l));
  let n = w.len() as int;
  a_look_copies_all(l);
  a_look_keeps_the_rules(l, per_tick, tid);
  nobody_stole_it(all, l.queue, tid);
  assert(w =~= all.subrange(0, n));
  fifo_queue_prefix_preserved(w, all, n);
  assert(all.take(all.len() as int) =~= all);
  place_after_events(all, tid, n, all.len() as int, p);
}

/// What it says: polls that find tid waiting use up at least one entry each. Why: only the poll of a task that was just stolen uses up
/// none, and the worker does not steal while tid waits.
proof fn polls_use_entries(l: ExecutorLog, per_tick: nat, tid: TaskId, start: int, end: int)
  requires
    executor_inv(l, per_tick),
    0 <= start <= end <= l.len(),
    is_tick_begin_at(l, start),
    tid_in_fifo_queue_at(l, start, tid),
    !tid_returned_ready_before(l, start, tid),
    never_stolen(l, tid),
    forall |i: int| start <= i < end ==> !#[trigger] is_poll_task_for_id_at(l, i, tid),
  ensures
    n_used(l.take(end)) - n_used(l.take(start)) >= count_poll_tasks_in_range(l, start, end),
  decreases end - start,
{
  if start < end {
    let i = end - 1;
    polls_use_entries(l, per_tick, tid, start, i);
    assert(l.take(end).drop_last() =~= l.take(i));
    polls_split(l, start, i, end);
    assert(count_poll_tasks_in_range(l, end, end) == 0);
    if is_poll_task_at(l, i) { a_poll_uses_an_entry(l, tid, start, i, per_tick); }
  }
}

/// What it says: what others do to the queue moves tid only forward. Why: they join behind it, or steal from the front.
proof fn others_move_it_forward(q: Seq<QueueEvent>, n: int)
  requires
    0 <= n <= q.len(),
    forall |i: int| n <= i < q.len() ==> !(#[trigger] q[i] is StolenFrom),
  ensures
    moved_by_others(q) <= moved_by_others(q.take(n)),
  decreases q.len(),
{
  if n == q.len() {
    assert(q.take(n) =~= q);
  } else {
    let r = q.drop_last();
    assert forall |i: int| n <= i < r.len() implies !(#[trigger] r[i] is StolenFrom) by { assert(r[i] == q[i]); }
    others_move_it_forward(r, n);
    assert(r.take(n) =~= q.take(n));
    assert(!(q[q.len() - 1] is StolenFrom));
  }
}

/// What it says: the worker saw tid at p, and did a tick. Then tid was polled, or at least `per_tick` fewer are before it.
/// Why: a tick has all its polls while tid waits, and each uses up an entry. Others can only move it forward too.
pub proof fn a_tick_moves_it(l: WorkerLogs, l2: WorkerLogs, per_tick: nat, tid: TaskId, p: int) -> (p2: int)
  requires
    executor_inv(l.worker, per_tick),
    news_ok(l),
    news_ok(l2),
    copy_is_right(l),
    copy_is_right(l2),
    no_look_in(l.queue),
    no_look_in(l2.queue),
    l.queue.is_prefix_of(l2.queue),
    executor_progress(l.worker, l2.worker, per_tick),
    nobody_steals(l2.queue, tid),
    !tid_returned_ready_before(l.worker, l.worker.len() as int, tid),
    ({
      let q = fifo_queue_at(l.worker, l.worker.len() as int);
      0 <= p < q.len() && q[p] == tid
    }),
  ensures
    has_poll_task_for_id_after(l2.worker, tid, l.worker.len() as int) || {
      let q = fifo_queue_at(l2.worker, l2.worker.len() as int);
      &&& 0 <= p2 < q.len() && q[p2] == tid
      &&& n_ahead(l2, p2) <= n_ahead(l, p) - per_tick
    },
{
  let (w, w2) = (l.worker, l2.worker);
  let (n, end) = (w.len() as int, w2.len() as int);
  let p2 = p + moved(w2) - moved(w);
  if !has_poll_task_for_id_after(w2, tid, n) {
    assert forall |i: int| n <= i < end implies !#[trigger] is_poll_task_for_id_at(w2, i, tid) by { assert(w2[i] == w2[i]); }
    assert(w =~= w2.subrange(0, n));
    assert(w2.take(n) =~= w && w2.take(end) =~= w2);
    fifo_queue_prefix_preserved(w, w2, n);
    returned_ready_prefix(w, w2, n, tid);
    not_finished_extends(w2, tid, n, end);
    nobody_stole_it(w2, l2.queue, tid);
    queue_rules_from_inv(w2, per_tick);
    place_after_events(w2, tid, n, end, p);
    assert(tid_in_fifo_queue_at(w2, n, tid));
    step_has_all_polls(w, w2, tid, per_tick);
    polls_use_entries(w2, per_tick, tid, n, end);
    a_look_copies_all(l);
    a_look_copies_all(l2);
    moved_by_others_and_polls(looked(l));
    moved_by_others_and_polls(looked(l2));
    news_use_nothing(l);
    news_use_nothing(l2);
    assert forall |m: int| l.queue.len() <= m < l2.queue.len() implies !(#[trigger] l2.queue[m] is StolenFrom) by {
      let c = copied(w2).len() as int;
      if m < c {
        let i = where_copied(w2, m);
        if i < n { copied_prefix(w2, i, n); assert(w2.take(i + 1).drop_last() =~= w2.take(i)); copied_prefix(w2, i + 1, n); }
        no_theft_while_it_waits(w2, tid, n, i, per_tick);
        assert(!is_theft_at(w2, i));
      } else {
        let i = end + m - c;
        assert(looked(l2)[i] == ExecutorEvent::Queue(l2.queue[m]));
        assert(!is_theft_at(looked(l2), i));
      }
    }
    others_move_it_forward(l2.queue, l.queue.len() as int);
    assert(l2.queue.take(l.queue.len() as int) =~= l.queue);
  }
  p2
}

/// What it says: a look uses up no entry. Why: it has no polls.
proof fn news_use_nothing(l: WorkerLogs)
  ensures
    n_used(looked(l)) == n_used(l.worker),
{
  let all = looked(l);
  assert(all.take(l.worker.len() as int) =~= l.worker);
  assert(all.take(all.len() as int) =~= all);
  assert forall |i: int| l.worker.len() <= i < all.len() implies !is_poll_task(#[trigger] all[i]) by { }
  no_polls_use_nothing(all, l.worker.len() as int);
}

proof fn no_polls_use_nothing(l: ExecutorLog, n: int)
  requires
    0 <= n <= l.len(),
    forall |i: int| n <= i < l.len() ==> !is_poll_task(#[trigger] l[i]),
  ensures
    n_used(l) == n_used(l.take(n)),
  decreases l.len(),
{
  if n == l.len() {
    assert(l.take(n) =~= l);
  } else {
    let r = l.drop_last();
    assert forall |i: int| n <= i < r.len() implies !is_poll_task(#[trigger] r[i]) by { assert(r[i] == l[i]); }
    no_polls_use_nothing(r, n);
    assert(r.take(n) =~= l.take(n));
    assert(!is_poll_task(l[l.len() - 1]));
  }
}

/// What it says: a task that joined at j is in the queue, or it was polled. Why: its entry stays until its poll, as no thief takes it. Used in
/// `every_task_finishes.rs`, for the start of the theorem.
pub proof fn joined_task_waits_or_was_polled(l: WorkerLogs, per_tick: nat, tid: TaskId, j: int)
  requires
    executor_inv(l.worker, per_tick),
    copy_is_right(l),
    news_ok(l),
    no_look_in(l.queue),
    nobody_steals(l.queue, tid),
    0 <= j < l.queue.len(),
    l.queue[j] is Joined && l.queue[j]->Joined_0.id == tid,
    !tid_returned_ready_before(l.worker, l.worker.len() as int, tid),
  ensures
    waiting(l).contains(tid) || has_poll_for_id(l.worker, tid),
{
  let all = looked(l);
  let end = all.len() as int;
  a_look_copies_all(l);
  a_look_keeps_the_rules(l, per_tick, tid);
  nobody_stole_it(all, l.queue, tid);
  let i = where_copied(all, j);
  joining_adds_tid_to_queue(all, tid, i);
  if tid_returned_ready_before(all, i + 1, tid) { returned_ready_stays(all, tid, i + 1, end); }
  tid_survives_or_polled_in_range(all, tid, i + 1, end);
  if exists |p: int| i + 1 <= p < end && is_poll_task_for_id_at(all, p, tid) {
    let p = choose |p: int| i + 1 <= p < end && is_poll_task_for_id_at(all, p, tid);
    assert(is_poll_task_at(all, p));
    assert(l.worker[p] == all[p]);
    assert(is_poll_task_for_id_at(l.worker, p, tid));
  } else {
    let k = choose |k: int| 0 <= k < waiting(l).len() && #[trigger] waiting(l)[k] == tid;
    assert(waiting(l)[k] == tid);
  }
}

proof fn returned_ready_stays(l: ExecutorLog, tid: TaskId, i: int, j: int)
  requires
    i <= j,
    tid_returned_ready_before(l, i, tid),
  ensures
    tid_returned_ready_before(l, j, tid),
{
}

}
