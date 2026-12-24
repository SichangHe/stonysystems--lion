use crate::proof::log_steps::*;
use crate::spec::fifo_queue::*;
use crate::spec::log::*;
#[cfg(verus_keep_ghost)]
use crate::types::queue_state::{lemma_spawned_in_both, spawned_in};
#[cfg(verus_keep_ghost)]
use crate::types::queues::{all_live, looked};
use crate::types::{Turn, TID};
use super::Executor;
use vstd::prelude::*;
use vstd::tokens::ValueToken;

verus! {

impl Executor {
  /// The executor took this unfinished task out of the queue for a poll that it has not ended yet.
  pub open spec fn is_open(self, turn: Turn) -> bool {
    &&& turn.wf()
    &&& self.seen@.value().polling == Some(turn.header())
    &&& self.seen@.value().live.contains(turn.id())
    &&& !self.seen@.value().queue.contains(turn.id())
    // Its poll uses up the first entry of the queue, or none if the task was just stolen.
    &&& self.inv_with(drop_n(self.queue(), next_uses(self.log@)))
    &&& poll_ok_at(self.log@, self.log@.len() as int, turn.id(), next_uses(self.log@))
  }

  /// The queue of IDs that the log implies.
  pub open spec fn queue(self) -> Seq<TID> {
    log_queue(self.log@)
  }

  /// The parts belong together.
  pub open spec fn parts_ok(self) -> bool {
    &&& self.seen@.instance_id() == self.wake_ctx.ids().queue.sm
    &&& self.ids@.id() == self.wake_ctx.ids().tasks
    &&& self.sleep@.id() == self.wake_ctx.ids().queue.sm
    &&& self.me.table_ids().of(self.me.number()) == Some(self.wake_ctx.ids())
    &&& self.event_interval >= 1
  }

  /// The log says what happened to everything but sleeps. `queue`: the tasks that wait, as far as the
  /// executor has seen them.
  pub open spec fn state_ok(self, queue: Seq<TID>) -> bool {
    &&& self.parts_ok()
    &&& steps_ok(self.log@)
    // What the log says of the queue is the start of the queue's own log.
    &&& queue_log(self.log@) == self.seen@.value().log
    &&& live_in(self.log@) == self.seen@.value().live
    // No other log names these as spawned, and no worker has the finished ones.
    &&& forall |id: TID| #[trigger] self.ids@@.contains(id) <==> spawned_in(self.seen@.value().log, id)
    &&& forall |id: TID| #[trigger] self.ids@.finished().contains(id) <==> finished(self.log@, id)
    &&& self.seen@.value().live.disjoint(self.ids@.finished())
    &&& all_live(self.seen@.value().queue, self.seen@.value().live)
    &&& self.seen@.value().queue == queue
  }

  /// The executor has looked at the queue since its last sleep, and the log has all sleeps.
  pub open spec fn is_awake(self) -> bool {
    self.sleep@@.stage is Awake && self.sleep@@.n_over == n_parks(self.log@)
  }

  /// `inv`, with `queue` in place of the queue the log implies. They differ
  /// between taking a task out and the log event that records its poll.
  pub open spec fn inv_with(self, queue: Seq<TID>) -> bool {
    self.state_ok(queue) && self.is_awake()
  }

  /// Holds between any two steps of the executor.
  pub open spec fn inv(self) -> bool {
    self.inv_with(self.queue()) && self.seen@.value().polling is None && !ends_with_theft(self.log@)
  }
}

/// `l2` is `l1` and then some events that satisfy `ok`.
pub open spec fn grows_by(l1: Log, l2: Log, ok: spec_fn(ExecutorEvent) -> bool) -> bool {
  &&& l1.len() <= l2.len()
  &&& l1 =~= l2.subrange(0, l1.len() as int)
  &&& forall |k: int| l1.len() <= k < l2.len() ==> ok(#[trigger] l2[k])
}

/// An event before a poll: what other threads did to the queue.
pub open spec fn is_prep() -> spec_fn(ExecutorEvent) -> bool {
  |e: ExecutorEvent| is_news(e) && !is_theft(e)
}

/// An event of the polling loop.
pub open spec fn in_loop() -> spec_fn(ExecutorEvent) -> bool {
  |e: ExecutorEvent| is_news(e) || is_found_empty(e) || is_poll_task(e)
}

pub proof fn grows_trans(a: Log, b: Log, c: Log, ok1: spec_fn(ExecutorEvent) -> bool, ok2: spec_fn(ExecutorEvent) -> bool)
  requires
    grows_by(a, b, ok1),
    grows_by(b, c, ok2),
    forall |e: ExecutorEvent| #[trigger] ok1(e) ==> ok2(e),
  ensures
    grows_by(a, c, ok2),
    forall |k: int| 0 <= k < b.len() ==> #[trigger] c[k] == b[k],
{
  assert forall |k: int| 0 <= k < b.len() implies #[trigger] c[k] == b[k] by {
    assert(b[k] == c.subrange(0, b.len() as int)[k]);
  }
  assert(a =~= c.subrange(0, a.len() as int)) by {
    assert forall |k: int| 0 <= k < a.len() implies a[k] == c[k] by {
      assert(a[k] == b.subrange(0, a.len() as int)[k]);
    }
  }
}

/// This part of the log names a steal from this worker.
pub open spec fn stolen_between(l: Log, start: int, end: int) -> bool {
  exists |k: int| start <= k < end && #[trigger] is_stolen_at(l, k)
}

/// Without a poll, the queue only grows, but for what others steal, and `n_polls` stays.
pub proof fn queue_grows(l1: Log, l2: Log, ok: spec_fn(ExecutorEvent) -> bool)
  requires
    grows_by(l1, l2, ok),
    forall |e: ExecutorEvent| #[trigger] ok(e) ==> !is_poll_task(e) && !is_theft(e),
  ensures
    log_queue(l1).len() <= log_queue(l2).len() || stolen_between(l2, l1.len() as int, l2.len() as int),
    n_polls(l1) == n_polls(l2),
  decreases l2.len(),
{
  if l1.len() == l2.len() {
    assert(l1 =~= l2);
  } else {
    let l = l2.drop_last();
    assert(l1 =~= l.subrange(0, l1.len() as int));
    queue_grows(l1, l, ok);
    after_push(l, l2.last());
    assert(l.push(l2.last()) =~= l2);
    assert(ok(l2[l2.len() - 1]));
    if stolen_between(l, l1.len() as int, l.len() as int) {
      let k = choose |k: int| l1.len() <= k < l.len() && #[trigger] is_stolen_at(l, k);
      assert(is_stolen_at(l2, k));
    }
    if is_stolen(l2.last()) { assert(is_stolen_at(l2, l2.len() - 1)); }
  }
}

/// The executor copies what is new in the queue's log to its own, and sees the tasks that joined.
pub proof fn state_after_look(pre: Executor, post: Executor)
  requires
    pre.state_ok(pre.queue()) && !ends_with_theft(pre.log@),
    looked(pre.seen@.value(), pre.ids@, post.seen@.value(), post.ids@),
    post == (Executor { seen: post.seen, ids: post.ids, sleep: post.sleep, log: post.log, ..pre }),
    post.seen@.instance_id() == pre.seen@.instance_id(),
    post.sleep@.id() == pre.sleep@.id(),
    post.log@ == with_news(pre.log@, post.seen@.value().news(pre.seen@.value())),
  ensures
    post.state_ok(post.queue()) && !ends_with_theft(post.log@),
    pre.queue().len() <= post.queue().len() || stolen_between(post.log@, pre.log@.len() as int, post.log@.len() as int),
    n_parks(post.log@) == n_parks(pre.log@),
    grows_by(pre.log@, post.log@, is_prep()),
{
  let (old, now) = (pre.seen@.value(), post.seen@.value());
  let news = now.news(old);
  after_news(pre.log@, news);
  steps_ok_after_news(pre.log@, news);
  assert(grows_by(pre.log@, post.log@, is_prep()));
  queue_grows(pre.log@, post.log@, is_prep());
  assert(queue_log(post.log@) =~= now.log);
  assert forall |id: TID| #[trigger] post.ids@@.contains(id) <==> spawned_in(now.log, id) by {
    lemma_spawned_in_both(old.log, news, id);
    assert(pre.ids@@.contains(id) <==> spawned_in(old.log, id));
  }
  assert forall |id: TID| #[trigger] post.ids@.finished().contains(id) <==> finished(post.log@, id) by {
    assert(pre.ids@.finished().contains(id) <==> finished(pre.log@, id));
  }
}

/// `state_after_look`, without a sleep before it.
pub proof fn inv_after_look(pre: Executor, post: Executor)
  requires
    pre.inv(),
    looked(pre.seen@.value(), pre.ids@, post.seen@.value(), post.ids@),
    post == (Executor { seen: post.seen, ids: post.ids, log: post.log, ..pre }),
    post.seen@.instance_id() == pre.seen@.instance_id(),
    post.log@ == with_news(pre.log@, post.seen@.value().news(pre.seen@.value())),
  ensures
    post.inv(),
    pre.queue().len() <= post.queue().len() || stolen_between(post.log@, pre.log@.len() as int, post.log@.len() as int),
    grows_by(pre.log@, post.log@, is_prep()),
{
  state_after_look(pre, post);
}

/// Logging an event that neither polls nor names a change to the queue. It may be that of a
/// sleep, which the executor has not looked after yet.
pub proof fn state_after_quiet_event(pre: Executor, post: Executor, e: ExecutorEvent)
  requires
    pre.state_ok(pre.queue()) && !ends_with_theft(pre.log@),
    post == (Executor { log: post.log, sleep: post.sleep, reactor: post.reactor, may_steal: post.may_steal, ..pre }),
    post.sleep@.id() == pre.sleep@.id(),
    post.log@ == pre.log@.push(e),
    !is_poll_task(e) && !is_news(e),
    is_found_empty(e) ==> pre.queue().len() == 0,
  ensures
    post.state_ok(post.queue()) && !ends_with_theft(post.log@),
    post.queue() == pre.queue(),
    n_parks(post.log@) == n_parks(pre.log@) + if is_park(e) { 1nat } else { 0 },
{
  after_push(pre.log@, e);
  no_thief(pre.log@, e);
  steps_ok_after_push(pre.log@, e);
  assert forall |id: TID| #[trigger] post.ids@.finished().contains(id) <==> finished(post.log@, id) by {
    assert(pre.ids@.finished().contains(id) <==> finished(pre.log@, id));
  }
}

/// `state_after_quiet_event` for any other event than that of a sleep.
pub proof fn inv_after_quiet_event(pre: Executor, post: Executor, e: ExecutorEvent)
  requires
    pre.inv(),
    post == (Executor { log: post.log, ..pre }),
    post.log@ == pre.log@.push(e),
    !is_poll_task(e) && !is_news(e) && !is_park(e),
    is_found_empty(e) ==> pre.queue().len() == 0,
  ensures
    post.inv(),
    post.queue() == pre.queue(),
{
  state_after_quiet_event(pre, post, e);
}

}
