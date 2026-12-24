use crate::proof::log_steps::*;
use crate::spec::fifo_queue::*;
use crate::spec::log::*;
#[cfg(verus_keep_ghost)]
use crate::types::queue_state::{joined_in, joined_of, spawned_in};
#[cfg(verus_keep_ghost)]
use crate::types::queues::looked;
use crate::types::{Entry, IdPair, Polled, TID};
#[cfg(verus_keep_ghost)]
use crate::types::Place;
use super::Executor;
use vstd::prelude::*;
use vstd::tokens::ValueToken;

verus! {

impl Executor {
  /// `id` names an unfinished task.
  pub open spec fn live(self, id: TID) -> bool {
    self.live_tasks.has_id(id) || spawned_in(self.seen@.value().queue, id)
  }

  /// `p` names a live task, whose ticket is out. So it is not in the queue.
  pub open spec fn is_live(self, p: IdPair) -> bool {
    &&& self.live_tasks@.contains(p.exec_id@) && self.live_tasks.id(p.exec_id@) == p.ghost_id@
    &&& self.turn@@ == Set::<nat>::empty().insert(p.exec_id@) && p.exec_id.holder() == Some(Place::Listed(self.turn@.id()))
    &&& forall |i: int| 0 <= i < self.seen@.value().queue.len() ==>
          (#[trigger] self.seen@.value().queue[i]).addr != p.exec_id@
  }

  /// The queue of IDs that the log implies.
  pub open spec fn queue(self) -> Seq<TID> {
    log_queue(self.log@)
  }

  /// The parts belong together.
  pub open spec fn parts_ok(self) -> bool {
    &&& self.live_tasks.wf()
    &&& self.live_tasks.ids() == self.wake_ctx.ids()
    &&& self.turn@.id() == self.wake_ctx.ids().turn
    &&& self.seen@.instance_id() == self.wake_ctx.ids().queue.sm
    &&& self.ids@.id() == self.wake_ctx.ids().tasks
    &&& self.sleep@.id() == self.wake_ctx.ids().queue.sm
    &&& self.event_interval >= 1
  }

  /// The log says what happened to everything but sleeps. `queue`: the tasks that wait, as far as the
  /// executor has seen them.
  pub open spec fn state_ok(self, queue: Seq<TID>) -> bool {
    &&& self.parts_ok()
    &&& steps_ok(self.log@)
    // What the log says of the queue is the start of the queue's own log.
    &&& queue_log(self.log@) == self.seen@.value().log
    &&& !self.seen@.value().over
    &&& forall |id: TID| #[trigger] self.live(id) <==> spawned(self.log@, id) && !finished(self.log@, id)
    &&& forall |id: TID| #[trigger] spawned(self.log@, id) <==> self.ids@@.contains(id)
    &&& self.live_tasks.names(self.seen@.value().queue)
    &&& ids(joined_of(self.seen@.value().queue)) == queue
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
    self.inv_with(self.queue()) && self.turn@@ == Set::<nat>::empty()
  }
}

/// `l2` is `l1` and then some events that satisfy `ok`.
pub open spec fn grows_by(l1: Log, l2: Log, ok: spec_fn(ExecutorEvent) -> bool) -> bool {
  &&& l1.len() <= l2.len()
  &&& l1 =~= l2.subrange(0, l1.len() as int)
  &&& forall |k: int| l1.len() <= k < l2.len() ==> ok(#[trigger] l2[k])
}

/// Each poll that the log has from `from` on was a real one: its receipt is in `polls`, at the poll's place in the log.
/// Nobody can copy a receipt, and only `poll_future` makes one.
pub open spec fn has_receipts(l: Log, from: int, polls: Map<int, Polled>) -> bool {
  forall |i: int| from <= i && #[trigger] is_poll_task_at(l, i) ==> polls.contains_key(i)
}

pub proof fn receipts_kept(l1: Log, l2: Log, from: int, polls: Map<int, Polled>)
  requires
    has_receipts(l1, from, polls),
    l1.len() <= l2.len(),
    l1 =~= l2.subrange(0, l1.len() as int),
    forall |k: int| l1.len() <= k < l2.len() ==> !is_poll_task(#[trigger] l2[k]),
  ensures
    has_receipts(l2, from, polls),
{
  assert forall |i: int| from <= i && #[trigger] is_poll_task_at(l2, i) implies polls.contains_key(i) by {
    assert(l1[i] == l2.subrange(0, l1.len() as int)[i]);
    assert(is_poll_task_at(l1, i));
  }
}

/// An event before a poll: what other code did to the queue.
pub open spec fn is_prep() -> spec_fn(ExecutorEvent) -> bool {
  |e: ExecutorEvent| is_news(e)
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

/// Without a poll, the queue only grows and `n_polls` stays.
pub proof fn queue_grows(l1: Log, l2: Log, ok: spec_fn(ExecutorEvent) -> bool)
  requires
    grows_by(l1, l2, ok),
    forall |e: ExecutorEvent| #[trigger] ok(e) ==> !is_poll_task(e),
  ensures
    log_queue(l1).len() <= log_queue(l2).len(),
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
  }
}

/// The executor copies what is new in the queue's log to its own, and sees the tasks that joined.
pub proof fn state_after_look(pre: Executor, post: Executor)
  requires
    pre.state_ok(pre.queue()),
    looked(&pre.live_tasks, pre.seen@.value(), pre.ids@, post.seen@.value(), post.ids@),
    post == (Executor { seen: post.seen, ids: post.ids, sleep: post.sleep, log: post.log, ..pre }),
    post.seen@.instance_id() == pre.seen@.instance_id(),
    post.sleep@.id() == pre.sleep@.id(),
    post.log@ == with_news(pre.log@, post.seen@.value().news(pre.seen@.value())),
  ensures
    post.state_ok(post.queue()),
    pre.queue().len() <= post.queue().len(),
    n_parks(post.log@) == n_parks(pre.log@),
    grows_by(pre.log@, post.log@, is_prep()),
{
  let (old, now) = (pre.seen@.value(), post.seen@.value());
  let (news, fresh) = (now.news(old), now.fresh(old));
  after_news(pre.log@, news);
  steps_ok_after_news(pre.log@, news);
  assert(ids(joined_of(now.queue)) =~= ids(joined_of(old.queue)) + ids(joined_of(fresh)));
  joined_spawns(fresh);
  assert forall |id: TID| #[trigger] spawned_in(now.queue, id) <==> spawned_in(old.queue, id) || spawned_in(fresh, id) by {
    let (q, a, b) = (now.queue, old.queue, fresh);
    assert(q == a + b);
    if spawned_in(q, id) {
      let i = choose |i: int| 0 <= i < q.len() && (#[trigger] q[i]).spawned && q[i].id == id;
      if i < a.len() { assert(a[i] == q[i]); } else { assert(b[i - a.len()] == q[i]); }
    }
    if spawned_in(a, id) {
      let i = choose |i: int| 0 <= i < a.len() && (#[trigger] a[i]).spawned && a[i].id == id;
      assert(q[i] == a[i]);
    }
    if spawned_in(b, id) {
      let i = choose |i: int| 0 <= i < b.len() && (#[trigger] b[i]).spawned && b[i].id == id;
      assert(q[a.len() + i] == b[i]);
    }
  }
  assert forall |id: TID| #[trigger] post.live(id) <==> spawned(post.log@, id) && !finished(post.log@, id) by {
    assert(pre.live(id) <==> spawned(pre.log@, id) && !finished(pre.log@, id));
    if finished(pre.log@, id) { finished_was_spawned(pre.log@, id); }
    if spawned_in(fresh, id) { assert(!pre.ids@@.contains(id)); }
  }
  assert forall |id: TID| #[trigger] spawned(post.log@, id) <==> post.ids@@.contains(id) by {
    assert(spawned(pre.log@, id) <==> pre.ids@@.contains(id));
  }
}

/// `state_after_look`, without a sleep before it.
pub proof fn inv_after_look(pre: Executor, post: Executor)
  requires
    pre.inv(),
    looked(&pre.live_tasks, pre.seen@.value(), pre.ids@, post.seen@.value(), post.ids@),
    post == (Executor { seen: post.seen, ids: post.ids, log: post.log, ..pre }),
    post.seen@.instance_id() == pre.seen@.instance_id(),
    post.log@ == with_news(pre.log@, post.seen@.value().news(pre.seen@.value())),
  ensures
    post.inv(),
    pre.queue().len() <= post.queue().len(),
    grows_by(pre.log@, post.log@, is_prep()),
{
  state_after_look(pre, post);
}

/// The log names the new tasks among those that joined.
proof fn joined_spawns(s: Seq<Entry>)
  ensures
    forall |id: TID| #[trigger] joined_of(s).contains(Joined { id, how: How::Spawned }) <==> spawned_in(s, id),
{
  assert forall |id: TID| #[trigger] joined_of(s).contains(Joined { id, how: How::Spawned }) <==> spawned_in(s, id) by {
    let j = Joined { id, how: How::Spawned };
    if joined_of(s).contains(j) {
      let i = choose |i: int| 0 <= i < s.len() && joined_of(s)[i] == j;
      assert(s[i].spawned && s[i].id == id);
    }
    if spawned_in(s, id) {
      let i = choose |i: int| 0 <= i < s.len() && (#[trigger] s[i]).spawned && s[i].id == id;
      assert(joined_of(s)[i] == j);
    }
  }
}

/// Logging an event that neither polls nor names a change to the queue. It may be that of a
/// sleep, which the executor has not looked after yet.
pub proof fn state_after_quiet_event(pre: Executor, post: Executor, e: ExecutorEvent)
  requires
    pre.state_ok(pre.queue()),
    post == (Executor { log: post.log, sleep: post.sleep, reactor: post.reactor, ..pre }),
    post.sleep@.id() == pre.sleep@.id(),
    post.log@ == pre.log@.push(e),
    !is_poll_task(e) && !is_news(e),
    is_found_empty(e) ==> pre.queue().len() == 0,
  ensures
    post.state_ok(post.queue()),
    post.queue() == pre.queue(),
    n_parks(post.log@) == n_parks(pre.log@) + if is_park(e) { 1nat } else { 0 },
{
  after_push(pre.log@, e);
  steps_ok_after_push(pre.log@, e);
  assert forall |id: TID| #[trigger] post.live(id) <==> spawned(post.log@, id) && !finished(post.log@, id) by {
    assert(pre.live(id) <==> spawned(pre.log@, id) && !finished(pre.log@, id));
  }
  assert forall |id: TID| #[trigger] spawned(post.log@, id) <==> post.ids@@.contains(id) by {
    assert(spawned(pre.log@, id) <==> pre.ids@@.contains(id));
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
