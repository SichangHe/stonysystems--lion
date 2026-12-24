use crate::proof::global_log::*;
use crate::proof::log_steps::*;
use crate::spec::fifo_queue::*;
use crate::spec::log::*;
#[cfg(verus_keep_ghost)]
use crate::types::global_queue::{looked, sent_own};
#[cfg(verus_keep_ghost)]
use crate::types::queues::{joined_of, logs_new, spawned_in};
use crate::types::{Entry, IdPair, Joins, PollResult, TID};
#[cfg(verus_keep_ghost)]
use lion_executor_spec::global_log::*;
#[cfg(verus_keep_ghost)]
use crate::types::Place;
#[cfg(verus_keep_ghost)]
use lion_executor_spec::invariants::looks_at_global_queue::*;
use super::Executor;
use vstd::prelude::*;
use vstd::tokens::{UniqueValueToken, ValueToken};

verus! {

/// The entries of sleeps.
pub open spec fn n_parks(l: Log) -> nat
  decreases l.len(),
{
  if l.len() == 0 { 0 } else { n_parks(l.drop_last()) + if is_park(l.last()) { 1nat } else { 0 } }
}

proof fn n_parks_after_push(l: Log, e: ExecutorEvent)
  ensures n_parks(l.push(e)) == n_parks(l) + if is_park(e) { 1nat } else { 0 },
{
  assert(l.push(e).drop_last() =~= l);
}

impl Executor {
  /// `id` names an unfinished task, given what the local queue holds.
  pub open spec fn live(self, local: Joins, id: TID) -> bool {
    self.task_slab.has_id(id) || spawned_in(local.queue(), id)
  }

  /// `p` names a live task, whose ticket is out.
  pub open spec fn is_live(self, p: IdPair) -> bool {
    &&& self.task_slab@.contains(p.exec_id@) && self.task_slab.id(p.exec_id@) == p.ghost_id@
    &&& self.turn@@ == Set::<nat>::empty().insert(p.exec_id@) && p.exec_id.holder() == Some(Place::Listed(self.turn@.id()))
  }

  /// The queue of IDs that the log implies.
  pub open spec fn queue(self) -> Seq<TID> {
    log_queue(self.log@)
  }

  /// The tasks in the real local queue are those in `queue`.
  pub open spec fn queue_ok(self, local: Joins, queue: Seq<TID>) -> bool {
    &&& local.taken <= local.history.len()
    &&& self.task_slab.names(local.queue())
    &&& ids(joined_of(local.queue())) == queue
  }

  /// The parts belong together.
  pub open spec fn parts_ok(self) -> bool {
    &&& self.task_slab.wf()
    &&& self.task_slab.ids() == self.wake_ctx.ids()
    &&& self.turn@.id() == self.wake_ctx.ids().turn
    &&& self.local@.instance_id() == self.wake_ctx.ids().local.sm
    &&& self.ids@.id() == self.wake_ctx.ids().tasks
    &&& self.receiver.ids() == self.wake_ctx.ids()
    &&& self.global@.id() == self.wake_ctx.ids().global
    &&& self.is_awake()
    &&& self.look_interval >= 1
    &&& self.batch >= 1
    &&& self.event_interval >= 1
  }

  /// The log says what happened to everything but the local queue, which it knows as `local`, with
  /// `logged` as the IDs that it names.
  pub open spec fn log_ok(self, local: Joins, logged: spec_fn(TID) -> bool) -> bool {
    &&& self.parts_ok()
    &&& self.sleep@@.n_over == n_parks(self.log@)
    &&& steps_ok(self.log@, self.look_interval as nat)
    &&& self.turns_left + polls_since_look_first(self.log@) == self.look_interval
    &&& forall |id: TID| #[trigger] self.live(local, id) <==> spawned(self.log@, id) && !finished(self.log@, id)
    &&& forall |id: TID| #[trigger] spawned(self.log@, id) <==> logged(id)
    &&& forall |id: TID| #[trigger] self.task_slab.yielded().count(id) == yields_waiting(self.log@, id)
    &&& yields_are_queued(self.log@, self.global@@)
    &&& logs_agree(self.log@, self.global@@)
    &&& first_in_first_out(self.global@@)
  }

  pub open spec fn logged(self) -> spec_fn(TID) -> bool {
    |id: TID| self.ids@@.contains(id)
  }

  /// `inv`, with `queue` in place of the queue the log implies. They differ
  /// between a change to the local queue and the log event that records it.
  pub open spec fn inv_with(self, queue: Seq<TID>) -> bool {
    self.log_ok(self.local@.value(), self.logged()) && self.queue_ok(self.local@.value(), queue)
  }

  /// The executor has looked at the local queue since its last sleep.
  pub open spec fn is_awake(self) -> bool {
    self.sleep@.id() == self.wake_ctx.ids().local.sm && self.sleep@@.stage is Awake
  }

  /// Holds between any two steps of the executor.
  pub open spec fn inv(self) -> bool {
    self.inv_with(self.queue()) && self.turn@@ == Set::<nat>::empty()
  }

  /// The set of live tasks, the global queue and the numbers did not change.
  pub open spec fn same_tasks(self, old: Self) -> bool {
    &&& self.task_slab == old.task_slab
    &&& self.wake_ctx == old.wake_ctx
    &&& self.receiver == old.receiver
    &&& self.global == old.global
    &&& self.turns_left == old.turns_left
    &&& self.same_numbers(old)
  }

  pub open spec fn same_numbers(self, old: Self) -> bool {
    &&& self.look_interval == old.look_interval
    &&& self.batch == old.batch
    &&& self.event_interval == old.event_interval
  }

  /// Only the log changed, apart from what `same_tasks` leaves out.
  pub open spec fn same_queues(self, old: Self) -> bool {
    &&& self.turn == old.turn
    &&& self.local == old.local
    &&& self.ids == old.ids
    &&& self.sleep == old.sleep
  }
}

/// `l2` is `l1` and then some events that satisfy `ok`.
pub open spec fn grows_by(l1: Log, l2: Log, ok: spec_fn(ExecutorEvent) -> bool) -> bool {
  &&& l1.len() <= l2.len()
  &&& l1 =~= l2.subrange(0, l1.len() as int)
  &&& forall |k: int| l1.len() <= k < l2.len() ==> ok(#[trigger] l2[k])
}

/// An event before a poll: a look at the global queue, or tasks that joined.
pub open spec fn is_prep() -> spec_fn(ExecutorEvent) -> bool {
  |e: ExecutorEvent| is_take_global(e) || is_wakes(e)
}

/// An event of the polling loop.
pub open spec fn in_loop() -> spec_fn(ExecutorEvent) -> bool {
  |e: ExecutorEvent| is_take_global(e) || is_wakes(e) || is_poll_task(e)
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

/// `l` with the tasks that joined outside of a turn and of a park, if there are any.
pub open spec fn with_wakes(l: Log, joined: Seq<Joined>) -> Log {
  if joined.len() == 0 { l } else { l.push(ExecutorEvent::Outbound(OutboundCall::Wakes { joined })) }
}

/// `joined_of`, and how a queue consists of what was there and what joined.
pub proof fn queue_splits(now: Joins, old: Joins)
  requires
    now.extends(old),
  ensures
    ids(joined_of(now.queue())) == ids(joined_of(old.queue())) + ids(joined_of(now.since(old))),
    forall |id: TID| #[trigger] spawned_in(now.queue(), id)
      <==> spawned_in(old.queue(), id) || spawned_in(now.since(old), id),
{
  let (q, a, b) = (now.queue(), old.queue(), now.since(old));
  assert(q == a + b);
  assert(ids(joined_of(q)) =~= ids(joined_of(a)) + ids(joined_of(b)));
  assert forall |id: TID| #[trigger] spawned_in(q, id) <==> spawned_in(a, id) || spawned_in(b, id) by {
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
}

/// The log names the new tasks among those that joined.
pub proof fn joined_spawns(s: Seq<Entry>)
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

/// The step that logs `e`: `log_ok` holds again if the parts changed as `e` says. `local0` and
/// `logged0` go with `pre`.
pub proof fn log_ok_after_push(
  pre: Executor, local0: Joins, logged0: spec_fn(TID) -> bool,
  post: Executor, local: Joins, logged: spec_fn(TID) -> bool, e: ExecutorEvent,
)
  requires
    pre.log_ok(local0, logged0),
    event_ok(pre.log@, e, pre.look_interval as nat),
    post.log@ == pre.log@.push(e),
    post.parts_ok(),
    post.look_interval == pre.look_interval,
    post.sleep@@.n_over == pre.sleep@@.n_over + if is_park(e) { 1nat } else { 0 },
    post.turns_left == if is_look_first(e) { pre.look_interval as int } else {
      pre.turns_left - if is_poll_task(e) { 1int } else { 0 }
    },
    forall |id: TID| #[trigger] post.live(local, id) <==> (pre.live(local0, id) || spawns(e, id)) && !finishes(e, id),
    forall |id: TID| #[trigger] spawns(e, id) ==> !logged0(id),
    forall |id: TID| #[trigger] logged(id) <==> logged0(id) || spawns(e, id),
    forall |id: TID| #[trigger] post.task_slab.yielded().count(id) == pre.task_slab.yielded().count(id)
      + if yields(e, id) { 1int } else { 0 } - if takes_yield(e, id) { 1int } else { 0 },
    if is_take_global(e) {
      looked(pre.global@@, post.global@@, get_global_entry(e))
    } else if is_poll_task(e) && get_poll_yielded(e) {
      sent_own(pre.global@@, post.global@@, Joined { id: get_poll_task_id(e), how: How::Yielded })
    } else {
      post.global@@ == pre.global@@
    },
  ensures
    post.log_ok(local, logged),
{
  after_push(pre.log@, e);
  n_parks_after_push(pre.log@, e);
  steps_ok_after_push(pre.log@, e, pre.look_interval as nat);
  if is_take_global(e) {
    look_is_logged(pre.global@@, post.global@@, get_global_entry(e));
    assert(yields_are_queued(post.log@, post.global@@)) by {
      assert forall |id: TID| #[trigger] yields_waiting(post.log@, id)
        <= global_queue(post.global@@).to_multiset().count(Joined { id, how: How::Yielded }) by {
        assert(post.task_slab.yielded().count(id) >= 0);
        assert(yields_waiting(pre.log@, id)
          <= global_queue(pre.global@@).to_multiset().count(Joined { id, how: How::Yielded }));
        look_keeps_others(pre.global@@, post.global@@, get_global_entry(e), Joined { id, how: How::Yielded });
      }
    }
  } else if is_poll_task(e) && get_poll_yielded(e) {
    let own = Joined { id: get_poll_task_id(e), how: How::Yielded };
    own_is_logged(pre.global@@, post.global@@, own);
    assert(yields_are_queued(post.log@, post.global@@)) by {
      assert forall |id: TID| #[trigger] yields_waiting(post.log@, id)
        <= global_queue(post.global@@).to_multiset().count(Joined { id, how: How::Yielded }) by {
        assert(yields_waiting(pre.log@, id)
          <= global_queue(pre.global@@).to_multiset().count(Joined { id, how: How::Yielded }));
      }
    }
  }
  assert forall |id: TID| #[trigger] post.live(local, id) <==> spawned(post.log@, id) && !finished(post.log@, id) by {
    assert(pre.live(local0, id) <==> spawned(pre.log@, id) && !finished(pre.log@, id));
    if spawns(e, id) && finished(pre.log@, id) {
      finished_was_spawned(pre.log@, pre.look_interval as nat, id);
    }
  }
  assert forall |id: TID| #[trigger] spawned(post.log@, id) <==> logged(id) by {
    assert(spawned(pre.log@, id) <==> logged0(id));
  }
}

/// Logging an event that neither polls nor takes from the global queue keeps the invariant, if
/// it names the tasks that joined. `local` is the real queue after the event.
pub proof fn inv_after_event(pre: Executor, post: Executor, e: ExecutorEvent, local: Joins, logged: spec_fn(TID) -> bool)
  requires
    pre.inv(),
    local.extends(pre.local@.value()),
    pre.task_slab.names(local.queue()),
    names_new(pre, logged, local.since(pre.local@.value())),
    post.same_tasks(pre),
    post.turn == pre.turn,
    post.local@.instance_id() == pre.local@.instance_id(),
    post.ids@.id() == pre.ids@.id(),
    post.is_awake(),
    post.sleep@@.n_over == pre.sleep@@.n_over + if is_park(e) { 1nat } else { 0 },
    post.log@ == pre.log@.push(e),
    get_joined(e) == joined_of(local.since(pre.local@.value())),
    !is_poll_task(e) && !is_take_global(e),
  ensures
    post.log_ok(local, logged),
    post.queue_ok(local, post.queue()),
    post.queue() == pre.queue() + ids(joined_of(local.since(pre.local@.value()))),
{
  let old = pre.local@.value();
  after_push(pre.log@, e);
  queue_splits(local, old);
  joined_spawns(local.since(old));
  assert(post.queue() =~= pre.queue() + ids(joined_of(local.since(old))));
  assert forall |id: TID| #[trigger] spawns(e, id) <==> spawned_in(local.since(old), id) by { }
  assert forall |id: TID| #[trigger] post.live(local, id) <==> pre.live(old, id) || spawns(e, id) by { }
  assert forall |id: TID| #[trigger] spawns(e, id) implies !(pre.logged())(id) by { }
  assert forall |id: TID| #[trigger] logged(id) <==> (pre.logged())(id) || spawns(e, id) by { }
  log_ok_after_push(pre, old, pre.logged(), post, local, logged, e);
}

/// `logged` has the new tasks among `joined` too, which the log of `pre` does not name.
pub open spec fn names_new(pre: Executor, logged: spec_fn(TID) -> bool, joined: Seq<Entry>) -> bool {
  &&& forall |id: TID| #[trigger] logged(id) <==> pre.ids@@.contains(id) || spawned_in(joined, id)
  &&& forall |id: TID| #[trigger] spawned_in(joined, id) ==> !pre.ids@@.contains(id)
}

/// As `inv_after_event`, for an event during which no task joined.
pub proof fn inv_after_quiet_event(pre: Executor, post: Executor, e: ExecutorEvent)
  requires
    pre.inv(),
    post.same_tasks(pre),
    post.same_queues(pre),
    post.log@ == pre.log@.push(e),
    get_joined(e) == Seq::<Joined>::empty(),
    !is_poll_task(e) && !is_park(e) && !is_take_global(e),
  ensures
    post.inv(),
    post.queue() == pre.queue(),
{
  let local = pre.local@.value();
  assert(local.since(local) =~= Seq::empty());
  assert(local.queue() =~= local.queue() + local.since(local));
  assert(joined_of(local.since(local)) =~= Seq::empty());
  inv_after_event(pre, post, e, local, post.logged());
  assert(post.queue() =~= pre.queue());
}

/// As `inv_after_event`, for `Wakes` or no event at all.
pub proof fn inv_after_wakes(pre: Executor, post: Executor, local: Joins, logged: spec_fn(TID) -> bool)
  requires
    pre.inv(),
    local.extends(pre.local@.value()),
    pre.task_slab.names(local.queue()),
    names_new(pre, logged, local.since(pre.local@.value())),
    post.same_tasks(pre),
    post.turn == pre.turn,
    post.local@.instance_id() == pre.local@.instance_id(),
    post.ids@.id() == pre.ids@.id(),
    post.is_awake(),
    post.sleep@@.n_over == pre.sleep@@.n_over,
    post.log@ == with_wakes(pre.log@, joined_of(local.since(pre.local@.value()))),
  ensures
    post.log_ok(local, logged),
    post.queue_ok(local, post.queue()),
    post.queue() == pre.queue() + ids(joined_of(local.since(pre.local@.value()))),
    grows_by(pre.log@, post.log@, is_prep()),
{
  let old = pre.local@.value();
  let joined = joined_of(local.since(old));
  if joined.len() == 0 {
    queue_splits(local, old);
    assert(pre.queue() + ids(joined) =~= pre.queue());
    assert forall |id: TID| !#[trigger] spawned_in(local.since(old), id) by { }
    assert forall |id: TID| #[trigger] post.live(local, id) <==> pre.live(old, id) by { }
    assert forall |id: TID| #[trigger] spawned(post.log@, id) <==> logged(id) by {
      assert(spawned(pre.log@, id) <==> (pre.logged())(id));
    }
  } else {
    inv_after_event(pre, post, post.log@.last(), local, logged);
    after_push(pre.log@, post.log@.last());
  }
}

}
