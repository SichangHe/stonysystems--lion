use vstd::prelude::*;
use crate::framework::action_safety::*;
use crate::proof::invariants::*;
use crate::spec::fifo_queue::*;
use crate::spec::log::*;
use crate::types::{PollResult, TID};
use lion_executor_spec::global_log::*;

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

/// The poll `e` ends with a yield of tid.
pub open spec fn yields(e: ExecutorEvent, tid: TID) -> bool {
  is_poll_task(e) && get_poll_task_id(e) == tid && get_poll_yielded(e)
}

/// The polls since the last look at the global queue before the local one, or since the start.
pub open spec fn polls_since_look_first(l: Log) -> nat
  decreases l.len(),
{
  if l.len() == 0 || is_look_first(l.last()) {
    0
  } else {
    polls_since_look_first(l.drop_last()) + if is_poll_task(l.last()) { 1nat } else { 0 }
  }
}

pub open spec fn n_polls(l: Log) -> nat
  decreases l.len(),
{
  if l.len() == 0 { 0 } else { n_polls(l.drop_last()) + if is_poll_task(l.last()) { 1nat } else { 0 } }
}

/// `e` may come next in the log.
pub open spec fn event_ok(l: Log, e: ExecutorEvent, every: nat) -> bool {
  &&& is_poll_task(e) ==> {
    let tid = get_poll_task_id(e);
    &&& spawned(l, tid)
    &&& get_poll_result(e) == PollResult::<()>::Invalid <==> finished(l, tid)
    &&& poll_ok_at(l, l.len() as int, tid, get_poll_consumed(e))
    &&& polls_since_look_first(l) < every
  }
  &&& is_look_first(e) ==>
    polls_since_look_first(l) >= every || forall |i: int| !#[trigger] is_look_first_at(l, i)
  &&& is_take_global(e) && get_global_entry(e) is Some ==> {
    let entry = get_global_entry(e)->0;
    entry.how is Yielded ==> yields_waiting(l, entry.id) > 0
  }
}

pub open spec fn steps_ok(l: Log, every: nat) -> bool {
  forall |i: int| 0 <= i < l.len() ==> event_ok(l.take(i), #[trigger] l[i], every)
}

pub proof fn steps_ok_after_push(l: Log, e: ExecutorEvent, every: nat)
  requires
    steps_ok(l, every),
    event_ok(l, e, every),
  ensures
    steps_ok(l.push(e), every),
{
  let l2 = l.push(e);
  assert forall |i: int| 0 <= i < l2.len() implies event_ok(l2.take(i), #[trigger] l2[i], every) by {
    if i < l.len() {
      assert(l2.take(i) =~= l.take(i));
      assert(l2[i] == l[i]);
    } else {
      assert(l2.take(i) =~= l);
    }
  }
}

/// What one more event does to all that the proofs compute from the log.
pub proof fn after_push(l: Log, e: ExecutorEvent)
  ensures
    ({
      let l2 = l.push(e);
      &&& forall |tid: TID| #[trigger] spawned(l2, tid) <==> spawned(l, tid) || spawns(e, tid)
      &&& forall |tid: TID| #[trigger] finished(l2, tid) <==> finished(l, tid) || finishes(e, tid)
      &&& polls_since_look_first(l2) == if is_look_first(e) { 0 } else {
        polls_since_look_first(l) + if is_poll_task(e) { 1nat } else { 0 }
      }
      &&& forall |tid: TID| #[trigger] yields_waiting(l2, tid) == yields_waiting(l, tid)
            + if yields(e, tid) { 1int } else { 0 } - if takes_yield(e, tid) { 1int } else { 0 }
      &&& n_polls(l2) == n_polls(l) + if is_poll_task(e) { 1nat } else { 0 }
      &&& looks_in_log(l2) == if is_take_global(e) { looks_in_log(l).push(get_global_entry(e)) } else { looks_in_log(l) }
      &&& log_queue(l2) == if is_look_first(e) {
        ids(get_joined(e)) + log_queue(l)
      } else if is_poll_task(e) {
        drop_n(log_queue(l), get_poll_consumed(e)) + ids(get_joined(e))
      } else {
        log_queue(l) + ids(get_joined(e))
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
  assert(log_queue(l) + ids(Seq::empty()) =~= log_queue(l));
  assert forall |tid: TID| #[trigger] spawned(l2, tid) <==> spawned(l, tid) || spawns(e, tid) by {
    if spawned(l, tid) {
      let j = choose |j: int| 0 <= j < n && j < l.len() && spawns(#[trigger] l[j], tid);
      assert(spawns(l2[j], tid));
    }
    if spawned(l2, tid) {
      let j = choose |j: int| 0 <= j < n + 1 && j < l2.len() && spawns(#[trigger] l2[j], tid);
      if j < n { assert(spawns(l[j], tid)); }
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
pub proof fn finished_was_spawned(l: Log, every: nat, tid: TID)
  requires
    steps_ok(l, every),
    finished(l, tid),
  ensures
    spawned(l, tid),
{
  let j = choose |j: int| #![trigger l[j]] 0 <= j < l.len() && is_poll_task_at(l, j) && get_poll_task_id(l[j]) == tid
    && get_poll_result(l[j]) == PollResult::<()>::Ready(());
  assert(event_ok(l.take(j), l[j], every));
  let k = choose |k: int| 0 <= k < j && k < l.take(j).len() && spawns(#[trigger] l.take(j)[k], tid);
  assert(spawns(l[k], tid));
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

/// Without a look first in [start, l.len()), all polls there count as since the last one.
proof fn polls_since_covers(l: Log, start: int)
  requires
    0 <= start <= l.len(),
    !looks_first_between(l, start, l.len() as int),
  ensures
    polls_since_look_first(l) >= n_polls(l) - n_polls(l.take(start)),
  decreases l.len() - start,
{
  if start < l.len() {
    let l1 = l.drop_last();
    assert(!is_look_first(l.last())) by { assert(!is_look_first_at(l, l.len() - 1)); }
    assert forall |p: int| start <= p < l1.len() implies !#[trigger] is_look_first_at(l1, p) by {
      assert(!is_look_first_at(l, p));
    }
    polls_since_covers(l1, start);
    assert(l1.take(start) =~= l.take(start));
  } else {
    assert(l.take(start) =~= l);
  }
}

/// After the look first at p, no more polls count than there are.
proof fn polls_since_is_bounded(l: Log, p: int)
  requires
    0 <= p < l.len(),
    is_look_first_at(l, p),
  ensures
    polls_since_look_first(l) <= n_polls(l) - n_polls(l.take(p)),
  decreases l.len(),
{
  n_polls_grows(l, p);
  if p < l.len() - 1 && !is_look_first(l.last()) {
    let l1 = l.drop_last();
    assert(is_look_first_at(l1, p));
    polls_since_is_bounded(l1, p);
    assert(l1.take(p) =~= l.take(p));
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
pub proof fn steps_follow_rules(l: Log, every: nat)
  requires
    steps_ok(l, every),
  ensures
    action_safety_satisfied(valid_task_polling(), l),
    action_safety_satisfied(fifo_task_selection(), l),
    action_safety_satisfied(looks_first_often(every), l),
    action_safety_satisfied(looks_first_rarely(every), l),
    action_safety_satisfied(takes_only_waiting_yields(), l),
{
  assert forall |i: int| 0 <= i < l.len() implies {
    &&& event_ok(l.take(i), #[trigger] l[i], every)
    &&& l.take(i) =~= l.subrange(0, i) && l.take(i).len() == i
    &&& forall |tid: TID| #[trigger] tid_was_spawned_before(l, i, tid) == spawned(l.take(i), tid)
    &&& forall |tid: TID| #[trigger] tid_returned_ready_before(l, i, tid) == finished(l.take(i), tid)
    &&& fifo_queue_at(l, i) == log_queue(l.take(i))
  } by {
    let pre = l.take(i);
    fifo_queue_prefix_preserved(pre, l, i);
    assert forall |tid: TID| #[trigger] tid_was_spawned_before(l, i, tid) == spawned(pre, tid) by {
      if tid_was_spawned_before(l, i, tid) {
        let j = choose |j: int| 0 <= j < i && j < l.len() && spawns(#[trigger] l[j], tid);
        assert(spawns(pre[j], tid));
      }
      if spawned(pre, tid) {
        let j = choose |j: int| 0 <= j < i && j < pre.len() && spawns(#[trigger] pre[j], tid);
        assert(spawns(l[j], tid));
      }
    }
    assert forall |tid: TID| #[trigger] tid_returned_ready_before(l, i, tid) == finished(pre, tid) by {
      returned_ready_prefix(pre, l, i, tid);
    }
  }
  let p = valid_task_polling();
  assert forall |i: int| #[trigger] (p.acceptance)(l, i) implies (p.validity)(l, i) by {
    assert(is_poll_task_at(l, i));
    assert(event_ok(l.take(i), l[i], every));
  }
  let p = fifo_task_selection();
  assert forall |i: int| #[trigger] (p.acceptance)(l, i) implies (p.validity)(l, i) by {
    assert(is_poll_task_at(l, i));
    assert(event_ok(l.take(i), l[i], every));
    poll_ok_prefix(l.take(i), l, i, get_poll_task_id(l[i]), get_poll_consumed(l[i]));
  }
  let p = takes_only_waiting_yields();
  assert forall |i: int| #[trigger] (p.acceptance)(l, i) implies (p.validity)(l, i) by {
    assert(is_take_global_at(l, i));
    assert(event_ok(l.take(i), l[i], every));
  }
  let p = looks_first_often(every);
  assert forall |i: int| #[trigger] (p.acceptance)(l, i) implies (p.validity)(l, i) by {
    assert(is_poll_task_at(l, i));
    let pre = l.take(i);
    assert(event_ok(pre, l[i], every));
    assert forall |start: int| 0 <= start <= i && !looks_first_between(l, start, i)
      implies #[trigger] count_poll_tasks_in_range(l, start, i) < every by {
      assert forall |q: int| start <= q < i implies !#[trigger] is_look_first_at(pre, q) by {
        assert(!is_look_first_at(l, q));
      }
      polls_since_covers(pre, start);
      count_polls(l, start, i);
      assert(pre.take(start) =~= l.take(start));
    }
  }
  let p = looks_first_rarely(every);
  assert forall |i: int| #[trigger] (p.acceptance)(l, i) implies (p.validity)(l, i) by {
    assert(is_look_first_at(l, i));
    let pre = l.take(i);
    assert(event_ok(pre, l[i], every));
    assert forall |q: int| 0 <= q < i && #[trigger] is_look_first_at(l, q)
      implies count_poll_tasks_in_range(l, q, i) >= every by {
      assert(is_look_first_at(pre, q));
      polls_since_is_bounded(pre, q);
      count_polls(l, q, i);
      assert(pre.take(q) =~= l.take(q));
    }
  }
}

}
