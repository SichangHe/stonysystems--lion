use vstd::prelude::*;
use crate::framework::action_safety::*;
use crate::proof::invariants::*;
use crate::spec::fifo_queue::*;
use crate::spec::log::*;
use crate::types::{PollResult, TID};
#[cfg(verus_keep_ghost)]
use crate::types::queue_state::joined_in;

// The rules about single events. Each is checked once, when the event is logged, as a claim about
// the event and the log before it (`event_ok`).

verus! {

/// Some event names tid as spawned.
pub open spec fn spawned(l: Log, tid: TID) -> bool {
  tid_was_spawned_before(l, l.len() as int, tid)
}

/// Some poll of tid returned Ready.
pub open spec fn finished(l: Log, tid: TID) -> bool {
  tid_returned_ready_before(l, l.len() as int, tid)
}

/// The queue that the log implies.
pub open spec fn log_queue(l: Log) -> Seq<TID> {
  fifo_queue_at(l, l.len() as int)
}

/// The poll `e` finishes tid.
pub open spec fn finishes(e: ExecutorEvent, tid: TID) -> bool {
  is_poll_task(e) && get_poll_task_id(e) == tid && get_poll_result(e) == PollResult::<()>::Ready(())
}

pub open spec fn n_polls(l: Log) -> nat
  decreases l.len(),
{
  if l.len() == 0 { 0 } else { n_polls(l.drop_last()) + if is_poll_task(l.last()) { 1nat } else { 0 } }
}

/// The entries of sleeps.
pub open spec fn n_parks(l: Log) -> nat
  decreases l.len(),
{
  if l.len() == 0 { 0 } else { n_parks(l.drop_last()) + if is_park(l.last()) { 1nat } else { 0 } }
}

/// What the log says of the queue, apart from the worker's looks in vain.
pub open spec fn queue_log(l: Log) -> Seq<QueueEvent>
  decreases l.len(),
{
  if l.len() == 0 {
    Seq::empty()
  } else {
    let rest = queue_log(l.drop_last());
    if is_news(l.last()) { rest.push(l.last()->Queue_0) } else { rest }
  }
}

/// `l`, and then what is new in the queue's log.
pub open spec fn with_news(l: Log, news: Seq<QueueEvent>) -> Log {
  l + news.map_values(|q: QueueEvent| ExecutorEvent::Queue(q))
}

/// `e` may come next in the log.
pub open spec fn event_ok(l: Log, e: ExecutorEvent) -> bool {
  &&& is_poll_task(e) ==> {
    let tid = get_poll_task_id(e);
    &&& spawned(l, tid)
    &&& get_poll_result(e) == PollResult::<()>::Invalid <==> finished(l, tid)
    &&& poll_ok_at(l, l.len() as int, tid, get_poll_consumed(e))
  }
  &&& is_found_empty(e) ==> log_queue(l).len() == 0
  // No code steals yet.
  &&& !is_stolen(e) && !is_theft(e)
}

pub open spec fn steps_ok(l: Log) -> bool {
  forall |i: int| 0 <= i < l.len() ==> event_ok(l.take(i), #[trigger] l[i])
}

pub proof fn steps_ok_after_push(l: Log, e: ExecutorEvent)
  requires
    steps_ok(l),
    event_ok(l, e),
  ensures
    steps_ok(l.push(e)),
{
  let l2 = l.push(e);
  assert forall |i: int| 0 <= i < l2.len() implies event_ok(l2.take(i), #[trigger] l2[i]) by {
    if i < l.len() {
      assert(l2.take(i) =~= l.take(i));
      assert(l2[i] == l[i]);
    } else {
      assert(l2.take(i) =~= l);
    }
  }
}

pub proof fn steps_ok_after_news(l: Log, news: Seq<QueueEvent>)
  requires
    steps_ok(l),
    forall |i: int| 0 <= i < news.len() ==> !(#[trigger] news[i] is FoundEmpty) && !is_steal(news[i]),
  ensures
    steps_ok(with_news(l, news)),
  decreases news.len(),
{
  if news.len() == 0 {
    assert(with_news(l, news) =~= l);
  } else {
    let e = ExecutorEvent::Queue(news.last());
    assert(with_news(l, news) =~= with_news(l, news.drop_last()).push(e));
    steps_ok_after_news(l, news.drop_last());
    steps_ok_after_push(with_news(l, news.drop_last()), e);
  }
}

/// What the news do to all that the proofs compute from the log: the tasks that joined are at the back
/// of the queue, and nothing else changes.
pub proof fn after_news(l: Log, news: Seq<QueueEvent>)
  requires
    forall |i: int| 0 <= i < news.len() ==> !(#[trigger] news[i] is FoundEmpty) && !is_steal(news[i]),
  ensures
    ({
      let l2 = with_news(l, news);
      &&& forall |tid: TID| #[trigger] spawned(l2, tid)
            <==> spawned(l, tid) || joined_in(news).contains(Joined { id: tid, how: How::Spawned })
      &&& forall |tid: TID| #[trigger] finished(l2, tid) <==> finished(l, tid)
      &&& n_polls(l2) == n_polls(l) && n_parks(l2) == n_parks(l)
      &&& queue_log(l2) == queue_log(l) + news
      &&& log_queue(l2) == log_queue(l) + ids(joined_in(news))
      &&& l =~= l2.subrange(0, l.len() as int)
      &&& forall |i: int| l.len() <= i < l2.len() ==> is_news(#[trigger] l2[i])
    }),
  decreases news.len(),
{
  let l2 = with_news(l, news);
  if news.len() == 0 {
    assert(l2 =~= l);
    assert(queue_log(l) + news =~= queue_log(l));
    assert(log_queue(l) + ids(joined_in(news)) =~= log_queue(l));
  } else {
    let rest = news.drop_last();
    let l1 = with_news(l, rest);
    let e = ExecutorEvent::Queue(news.last());
    assert(l2 =~= l1.push(e));
    after_news(l, rest);
    after_push(l1, e);
    assert(news =~= rest.push(news.last()));
    assert(queue_log(l2) =~= queue_log(l) + news);
    let (j0, j) = (joined_in(rest), joined_in(news));
    if let QueueEvent::Joined(x) = news.last() {
      assert(j == j0.push(x));
      assert(ids(j) =~= ids(j0).push(x.id));
      assert(log_queue(l2) =~= log_queue(l) + ids(j));
      assert forall |y: Joined| #[trigger] j.contains(y) <==> j0.contains(y) || x == y by {
        if j0.contains(y) { let i = choose |i: int| 0 <= i < j0.len() && j0[i] == y; assert(j[i] == y); }
        if x == y { assert(j[j0.len() as int] == y); }
      }
    }
    assert forall |tid: TID| #[trigger] spawned(l2, tid)
      <==> spawned(l, tid) || j.contains(Joined { id: tid, how: How::Spawned }) by {
      assert(spawned(l2, tid) <==> spawned(l1, tid) || spawns(e, tid) || brings(e, tid));
    }
  }
}

/// A longer log of the worker says as much of the queue's log, or more.
pub proof fn queue_log_grows(l: Log, l2: Log)
  requires l.is_prefix_of(l2),
  ensures queue_log(l).is_prefix_of(queue_log(l2)),
  decreases l2.len(),
{
  if l.len() == l2.len() {
    assert(l =~= l2);
  } else {
    assert(l.is_prefix_of(l2.drop_last()));
    queue_log_grows(l, l2.drop_last());
  }
}

/// What one more event does to all that the proofs compute from the log.
pub proof fn after_push(l: Log, e: ExecutorEvent)
  ensures
    ({
      let l2 = l.push(e);
      &&& forall |tid: TID| #[trigger] spawned(l2, tid) <==> spawned(l, tid) || spawns(e, tid) || brings(e, tid)
      &&& forall |tid: TID| #[trigger] finished(l2, tid) <==> finished(l, tid) || finishes(e, tid)
      &&& n_polls(l2) == n_polls(l) + if is_poll_task(e) { 1nat } else { 0 }
      &&& n_parks(l2) == n_parks(l) + if is_park(e) { 1nat } else { 0 }
      &&& queue_log(l2) == if is_news(e) { queue_log(l).push(e->Queue_0) } else { queue_log(l) }
      &&& log_queue(l2) == if is_poll_task(e) {
        drop_n(log_queue(l), get_poll_consumed(e))
      } else if let ExecutorEvent::Queue(QueueEvent::Joined(j)) = e {
        log_queue(l).push(j.id)
      } else if is_stolen(e) || is_theft(e) {
        queue_after(log_queue(l), e->Queue_0)
      } else {
        log_queue(l)
      }
      &&& l =~= l2.subrange(0, l.len() as int)
      &&& l2[l.len() as int] == e
    }),
{
  let l2 = l.push(e);
  let n = l.len() as int;
  assert(l2.drop_last() =~= l);
  assert(l2[n] == e);
  fifo_queue_prefix_preserved(l, l2, n);
  assert forall |tid: TID| #[trigger] spawned(l2, tid) <==> spawned(l, tid) || spawns(e, tid) || brings(e, tid) by {
    if spawned(l, tid) {
      let j = choose |j: int| 0 <= j < n && j < l.len() && (spawns(#[trigger] l[j], tid) || brings(l[j], tid));
      assert(l2[j] == l[j]);
    }
    if spawned(l2, tid) {
      let j = choose |j: int| 0 <= j < n + 1 && j < l2.len() && (spawns(#[trigger] l2[j], tid) || brings(l2[j], tid));
      if j < n { assert(l[j] == l[j]); }
    }
  }
  assert forall |tid: TID| #[trigger] finished(l2, tid) <==> finished(l, tid) || finishes(e, tid) by {
    if finished(l, tid) {
      let j = choose |j: int| #![trigger l[j]] 0 <= j < n && is_poll_task_at(l, j) && get_poll_task_id(l[j]) == tid
        && get_poll_result(l[j]) == PollResult::<()>::Ready(());
      assert(l2[j] == l[j]);
    }
    if finished(l2, tid) {
      let j = choose |j: int| #![trigger l2[j]] 0 <= j < n + 1 && is_poll_task_at(l2, j) && get_poll_task_id(l2[j]) == tid
        && get_poll_result(l2[j]) == PollResult::<()>::Ready(());
      if j < n { assert(l2[j] == l[j]); }
    }
    if finishes(e, tid) { assert(is_poll_task_at(l2, n)); }
  }
}

/// A task that finished was spawned.
pub proof fn finished_was_spawned(l: Log, tid: TID)
  requires
    steps_ok(l),
    finished(l, tid),
  ensures
    spawned(l, tid),
{
  let j = choose |j: int| #![trigger l[j]] 0 <= j < l.len() && is_poll_task_at(l, j) && get_poll_task_id(l[j]) == tid
    && get_poll_result(l[j]) == PollResult::<()>::Ready(());
  assert(event_ok(l.take(j), l[j]));
  let k = choose |k: int| 0 <= k < j && k < l.take(j).len() && (spawns(#[trigger] l.take(j)[k], tid) || brings(l.take(j)[k], tid));
  assert(l[k] == l[k]);
}

/// `count_poll_tasks_in_range` by `n_polls`.
pub proof fn count_polls(l: Log, start: int, end: int)
  requires
    0 <= start <= end <= l.len(),
  ensures
    count_poll_tasks_in_range(l, start, end) == n_polls(l.take(end)) - n_polls(l.take(start)),
  decreases end - start,
{
  if start < end {
    count_polls(l, start + 1, end);
    assert(l.take(start + 1).drop_last() =~= l.take(start));
  }
}

pub proof fn n_polls_grows(l: Log, i: int)
  requires 0 <= i <= l.len(),
  ensures n_polls(l.take(i)) <= n_polls(l),
  decreases l.len(),
{
  if i < l.len() {
    n_polls_grows(l.drop_last(), i);
    assert(l.drop_last().take(i) =~= l.take(i));
  } else {
    assert(l.take(i) =~= l);
  }
}

/// More polls mean that there is one.
pub proof fn n_polls_witness(l: Log, i: int) -> (q: int)
  requires
    0 <= i <= l.len(),
    n_polls(l.take(i)) < n_polls(l),
  ensures
    i <= q < l.len() && is_poll_task_at(l, q),
  decreases l.len(),
{
  if i == l.len() { assert(l.take(i) =~= l); }
  if is_poll_task(l.last()) {
    l.len() - 1
  } else {
    let l1 = l.drop_last();
    assert(l1.take(i) =~= l.take(i));
    n_polls_witness(l1, i)
  }
}

/// `event_ok` for all events gives the rules of the shared crate.
pub proof fn steps_follow_rules(l: Log)
  requires
    steps_ok(l),
  ensures
    action_safety_satisfied(valid_task_polling(), l),
    action_safety_satisfied(fifo_task_selection(), l),
    action_safety_satisfied(finds_what_waits(), l),
    action_safety_satisfied(thieves_take_the_first(), l),
    action_safety_satisfied(steals_when_empty(), l),
{
  assert forall |i: int| 0 <= i < l.len() implies {
    &&& event_ok(l.take(i), #[trigger] l[i])
    &&& l.take(i) =~= l.subrange(0, i) && l.take(i).len() == i
    &&& forall |tid: TID| #[trigger] tid_was_spawned_before(l, i, tid) == spawned(l.take(i), tid)
    &&& forall |tid: TID| #[trigger] tid_returned_ready_before(l, i, tid) == finished(l.take(i), tid)
    &&& fifo_queue_at(l, i) == log_queue(l.take(i))
  } by {
    let pre = l.take(i);
    fifo_queue_prefix_preserved(pre, l, i);
    assert forall |tid: TID| #[trigger] tid_was_spawned_before(l, i, tid) == spawned(pre, tid) by {
      if tid_was_spawned_before(l, i, tid) {
        let j = choose |j: int| 0 <= j < i && j < l.len() && (spawns(#[trigger] l[j], tid) || brings(l[j], tid));
        assert(pre[j] == l[j]);
      }
      if spawned(pre, tid) {
        let j = choose |j: int| 0 <= j < i && j < pre.len() && (spawns(#[trigger] pre[j], tid) || brings(pre[j], tid));
        assert(l[j] == l[j]);
      }
    }
    assert forall |tid: TID| #[trigger] tid_returned_ready_before(l, i, tid) == finished(pre, tid) by {
      returned_ready_prefix(pre, l, i, tid);
    }
  }
  let p = valid_task_polling();
  assert forall |i: int| #[trigger] (p.acceptance)(l, i) implies (p.validity)(l, i) by {
    assert(is_poll_task_at(l, i));
    assert(event_ok(l.take(i), l[i]));
  }
  let p = fifo_task_selection();
  assert forall |i: int| #[trigger] (p.acceptance)(l, i) implies (p.validity)(l, i) by {
    assert(is_poll_task_at(l, i));
    assert(event_ok(l.take(i), l[i]));
    poll_ok_prefix(l.take(i), l, i, get_poll_task_id(l[i]), get_poll_consumed(l[i]));
  }
  let p = thieves_take_the_first();
  assert forall |i: int| #[trigger] (p.acceptance)(l, i) implies (p.validity)(l, i) by {
    assert(is_stolen_at(l, i));
    assert(event_ok(l.take(i), l[i]));
  }
  let p = steals_when_empty();
  assert forall |i: int| #[trigger] (p.acceptance)(l, i) implies (p.validity)(l, i) by {
    assert(is_theft_at(l, i));
    assert(event_ok(l.take(i), l[i]));
  }
  let p = finds_what_waits();
  assert forall |i: int| #[trigger] (p.acceptance)(l, i) implies (p.validity)(l, i) by {
    assert(is_found_empty_at(l, i));
    assert(event_ok(l.take(i), l[i]));
  }
}

}
