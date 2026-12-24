use vstd::prelude::*;
use crate::framework::action_safety::*;
use crate::proof::invariants::*;
use crate::spec::fifo_queue::*;
use crate::spec::log::*;
use crate::types::{PollResult, TID};
#[cfg(verus_keep_ghost)]
use crate::types::queue_state::{is_from_others, live_after, live_after_news, news_ok, queue_after_news};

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

/// The worker's unfinished tasks: they came to it, and were neither stolen since nor finished.
pub open spec fn live_in(l: Log) -> Set<TID>
  decreases l.len(),
{
  if l.len() == 0 {
    Set::empty()
  } else {
    let (live, e) = (live_in(l.drop_last()), l.last());
    if let ExecutorEvent::Queue(q) = e {
      live_after(live, q)
    } else if finishes(e, get_poll_task_id(e)) {
      live.remove(get_poll_task_id(e))
    } else {
      live
    }
  }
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

/// The worker has just stolen, and must poll the first of the stolen tasks next.
pub open spec fn ends_with_theft(l: Log) -> bool {
  l.len() > 0 && is_theft(l.last())
}

/// How many entries of the queue the next poll uses up. A task that was just stolen was never in the queue.
pub open spec fn next_uses(l: Log) -> nat {
  if ends_with_theft(l) { 0 } else { 1 }
}

/// `e` is no steal that may not come next, nor any other event that may not follow a steal.
#[verifier::opaque]
pub open spec fn thief_ok(l: Log, e: ExecutorEvent) -> bool {
  &&& is_theft(e) ==> found_empty_in_tick(l, l.len() as int)
  &&& ends_with_theft(l) ==> is_poll_task(e) && get_poll_consumed(e) == 0
}

/// Most events.
pub proof fn no_thief(l: Log, e: ExecutorEvent)
  requires !is_theft(e) && !ends_with_theft(l),
  ensures thief_ok(l, e),
{
  reveal(thief_ok);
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
  &&& is_stolen(e) ==> is_from_others(log_queue(l), e->Queue_0)
  &&& thief_ok(l, e)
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
    news_ok(log_queue(l), news),
    !ends_with_theft(l),
  ensures
    steps_ok(with_news(l, news)),
    !ends_with_theft(with_news(l, news)),
  decreases news.len(),
{
  if news.len() == 0 {
    assert(with_news(l, news) =~= l);
  } else {
    let e = ExecutorEvent::Queue(news.last());
    assert(with_news(l, news) =~= with_news(l, news.drop_last()).push(e));
    steps_ok_after_news(l, news.drop_last());
    after_news(l, news.drop_last());
    no_thief(with_news(l, news.drop_last()), e);
    steps_ok_after_push(with_news(l, news.drop_last()), e);
  }
}

/// What the news do to all that the proofs compute from the log.
pub proof fn after_news(l: Log, news: Seq<QueueEvent>)
  requires
    news_ok(log_queue(l), news),
  ensures
    ({
      let l2 = with_news(l, news);
      &&& live_in(l2) == live_after_news(live_in(l), news)
      &&& forall |tid: TID| #[trigger] finished(l2, tid) <==> finished(l, tid)
      &&& n_polls(l2) == n_polls(l) && n_parks(l2) == n_parks(l)
      &&& queue_log(l2) == queue_log(l) + news
      &&& log_queue(l2) == queue_after_news(log_queue(l), news)
      &&& l =~= l2.subrange(0, l.len() as int)
      &&& forall |i: int| l.len() <= i < l2.len() ==> is_news(#[trigger] l2[i]) && !is_theft(l2[i])
    }),
  decreases news.len(),
{
  let l2 = with_news(l, news);
  if news.len() == 0 {
    assert(l2 =~= l);
    assert(queue_log(l) + news =~= queue_log(l));
  } else {
    let rest = news.drop_last();
    let l1 = with_news(l, rest);
    let e = ExecutorEvent::Queue(news.last());
    assert(l2 =~= l1.push(e));
    after_news(l, rest);
    after_push(l1, e);
    assert(news =~= rest.push(news.last()));
    assert(queue_log(l2) =~= queue_log(l) + news);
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
      &&& live_in(l2) == if let ExecutorEvent::Queue(q) = e {
        live_after(live_in(l), q)
      } else if finishes(e, get_poll_task_id(e)) {
        live_in(l).remove(get_poll_task_id(e))
      } else {
        live_in(l)
      }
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

/// A live task came to this worker.
pub proof fn live_was_spawned(l: Log, tid: TID)
  requires live_in(l).contains(tid),
  ensures spawned(l, tid),
  decreases l.len(),
{
  let (l1, e) = (l.drop_last(), l.last());
  assert(l1.push(e) =~= l);
  after_push(l1, e);
  if live_in(l1).contains(tid) { live_was_spawned(l1, tid); } else { assert(spawns(e, tid) || brings(e, tid)); }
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

proof fn thief_ok_at(l: Log, i: int)
  requires steps_ok(l) && 0 <= i < l.len(),
  ensures
    thief_ok(l.take(i), l[i]),
    is_poll_task(l[i]) && get_poll_consumed(l[i]) == 0 ==> just_stolen(l.take(i), i, get_poll_task_id(l[i])),
{
  assert(event_ok(l.take(i), l[i]));
}

/// `steps_follow_rules`, for what the log says of this worker's steals.
proof fn thieves_follow_rules(l: Log)
  requires
    steps_ok(l),
  ensures
    action_safety_satisfied(steals_when_empty(), l),
    action_safety_satisfied(stolen_task_runs_next(), l),
{
  hide(steps_ok);
  let p = steals_when_empty();
  assert forall |i: int| #[trigger] (p.acceptance)(l, i) implies (p.validity)(l, i) by {
    assert(is_theft_at(l, i));
    let pre = l.take(i);
    thief_ok_at(l, i);
    reveal(thief_ok);
    let q = choose |q: int| 0 <= q < i && #[trigger] is_found_empty_at(pre, q) && no_tick_begin_between(pre, q, i);
    assert(is_found_empty_at(l, q));
    assert forall |k: int| q < k < i implies !is_tick_begin_at(l, k) by { assert(!is_tick_begin_at(pre, k)); }
    assert(no_tick_begin_between(l, q, i));
  }
  let p = stolen_task_runs_next();
  assert forall |i: int| #[trigger] (p.acceptance)(l, i) implies (p.validity)(l, i) by {
    assert(is_theft_at(l, i));
    if i + 1 < l.len() {
      let pre = l.take(i + 1);
      assert(pre.last() == l[i]);
      thief_ok_at(l, i + 1);
      reveal(thief_ok);
    }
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
    action_safety_satisfied(stolen_task_runs_next(), l),
{
  thieves_follow_rules(l);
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
  let p = finds_what_waits();
  assert forall |i: int| #[trigger] (p.acceptance)(l, i) implies (p.validity)(l, i) by {
    assert(is_found_empty_at(l, i));
    assert(event_ok(l.take(i), l[i]));
  }
}

}
