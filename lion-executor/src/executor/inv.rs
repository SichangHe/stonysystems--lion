use crate::proof::helpers::*;
use crate::proof::invariants::*;
use crate::spec::fifo_queue::*;
use crate::spec::log::*;
use crate::types::{IdPair, Joins, PollResult, TaskView, TID};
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
  /// The live tasks as the log names them: one entry per live ghost ID.
  pub open spec fn live_tasks(self) -> IMap<TID, TaskView> {
    IMap::new(
      |g: TID| exists |r: TID| #[trigger] self.live_map@.contains_key(r) && self.live_map@[r] == g,
      |g: TID| TaskView { id: g },
    )
  }

  /// `p` names a live task under its current ghost ID, whose ticket the queue gave out.
  pub open spec fn is_live(self, p: IdPair) -> bool {
    &&& self.live_map@.contains_key(p.exec_id@) && self.live_map@[p.exec_id@] == p.ghost_id@
    &&& self.turn@@ == Set::<nat>::empty().insert(p.exec_id@) && p.exec_id.holder() == Some(self.turn@.id())
  }

  /// The FIFO queue of ghost IDs that the log implies.
  pub open spec fn queue(self) -> Seq<TID> {
    fifo_queue_at(self.log@, self.log@.len() as int)
  }

  /// How the log names some live tasks.
  pub open spec fn names(self, tasks: Seq<nat>) -> Seq<TID> {
    Seq::new(tasks.len(), |i: int| self.live_map@[tasks[i]])
  }

  /// The tasks in the real local queue are those in `queue`, all of them live.
  pub open spec fn queue_ok(self, local: Joins, queue: Seq<TID>) -> bool {
    &&& local.taken <= local.history.len()
    &&& local.queue().len() == queue.len()
    &&& forall |k: int| 0 <= k < queue.len() ==> {
      &&& self.live_map@.contains_key(#[trigger] local.queue()[k])
      &&& self.live_map@[local.queue()[k]] == queue[k]
    }
  }

  /// `inv`, with `queue` in place of the queue the log implies. They differ
  /// between a change to the local queue and the log event that records it.
  pub open spec fn inv_with(self, queue: Seq<TID>) -> bool {
    self.inv_at(self.local@.value(), queue)
  }

  /// `local` stands for the real local queue, as the executor last saw it.
  pub open spec fn inv_at(self, local: Joins, queue: Seq<TID>) -> bool {
    &&& self.task_slab.wf()
    &&& self.task_slab.ids() == self.wake_ctx.ids()
    &&& self.turn@.id() == self.wake_ctx.ids().turn
    &&& self.local@.instance_id() == self.wake_ctx.ids().local.sm
    &&& self.deferred@.instance_id() == self.wake_ctx.ids().deferred.sm
    &&& self.is_awake()
    &&& self.sleep@@.n_over == n_parks(self.log@)
    &&& forall |r: TID| #![trigger self.live_map@.contains_key(r)] #![trigger self.task_slab@.contains(r)]
          self.live_map@.contains_key(r) <==> self.task_slab@.contains(r)
    &&& forall |r1: TID, r2: TID| #[trigger] self.live_map@.contains_key(r1)
          && #[trigger] self.live_map@.contains_key(r2)
          && self.live_map@[r1] == self.live_map@[r2] ==> r1 == r2
    &&& slab_matches_log(self.live_tasks(), self.log@)
    &&& forall |g: TID| #[trigger] tid_was_injected_before(self.log@, self.log@.len() as int, g) ==>
          g < self.ids@.next()
    &&& inv_valid_task_polling(self.log@)
    &&& all_queue_tids_injected(self.log@, queue)
    &&& self.queue_ok(local, queue)
  }

  /// The executor has looked at the local queue since its last sleep.
  pub open spec fn is_awake(self) -> bool {
    self.sleep@.id() == self.wake_ctx.ids().local.sm && self.sleep@@.stage is Awake
  }

  /// Holds between any two steps of the executor.
  pub open spec fn inv(self) -> bool {
    self.inv_with(self.queue()) && self.turn@@ == Set::<nat>::empty()
  }

  /// The set of live tasks and their IDs did not change.
  pub open spec fn same_tasks(self, old: Self) -> bool {
    &&& self.task_slab == old.task_slab
    &&& self.live_map == old.live_map
    &&& self.ids == old.ids
    &&& self.wake_ctx == old.wake_ctx
  }

  /// Only the log changed, apart from what `same_tasks` leaves out.
  pub open spec fn same_queues(self, old: Self) -> bool {
    &&& self.turn == old.turn
    &&& self.local == old.local
    &&& self.deferred == old.deferred
    &&& self.sleep == old.sleep
  }

  /// One `Drain` event from `source` was logged and its tasks joined the queue.
  pub open spec fn drained(self, old: Self, source: DrainSource) -> bool {
    &&& self.inv()
    &&& self.same_tasks(old)
    &&& exists |task_ids: Seq<TID>| {
      &&& self.log@ == old.log@.push(ExecutorEvent::Outbound(OutboundCall::Drain { source, task_ids }))
      &&& self.queue() == old.queue() + task_ids
    }
  }
}

/// A live task was injected and has not finished.
pub proof fn live_unfinished(s: Executor, queue: Seq<TID>, r: TID)
  requires
    s.inv_with(queue),
    s.live_map@.contains_key(r),
  ensures
    tid_was_injected_before(s.log@, s.log@.len() as int, s.live_map@[r]),
    !tid_returned_ready_before(s.log@, s.log@.len() as int, s.live_map@[r]),
{
  assert(s.live_tasks().contains_key(s.live_map@[r]));
}

/// Appending `e` injects at most the task that `e` names.
proof fn injected_after_push(l: Log, e: ExecutorEvent, g: TID)
  ensures
    tid_was_injected_before(l.push(e), l.push(e).len() as int, g) <==>
      tid_was_injected_before(l, l.len() as int, g)
      || is_pop_injection(e) && get_pop_injection_task(e) == Some(TaskView { id: g }),
{
  let l2 = l.push(e);
  if tid_was_injected_before(l, l.len() as int, g) {
    e4_witness_survives_extension(l, l2, l.len() as int, g);
  }
  if is_pop_injection(e) && get_pop_injection_task(e) == Some(TaskView { id: g }) {
    assert(is_pop_injection_at(l2, l.len() as int));
  }
}

/// `l` with the tasks that joined outside of a turn and of a park, if there are any.
pub open spec fn with_wakes(l: Log, joined: Seq<TID>) -> Log {
  if joined.len() == 0 { l } else { l.push(ExecutorEvent::Outbound(OutboundCall::Wakes { joined })) }
}

/// Seen now as `local`, the real queue is `queue` and the tasks that joined.
proof fn queue_ok_extended(pre: Executor, local: Joins, queue: Seq<TID>)
  requires
    pre.inv_with(queue),
    local.extends(pre.local@.value()),
    pre.task_slab.contains_all(local.queue()),
  ensures
    pre.queue_ok(local, queue + pre.names(local.since(pre.local@.value()))),
    all_queue_tids_injected(pre.log@, queue + pre.names(local.since(pre.local@.value()))),
{
  let (before, joined) = (pre.local@.value().queue(), local.since(pre.local@.value()));
  let queue2 = queue + pre.names(joined);
  assert forall |k: int| 0 <= k < queue2.len() implies {
    &&& pre.live_map@.contains_key(#[trigger] local.queue()[k])
    &&& pre.live_map@[local.queue()[k]] == queue2[k]
    &&& tid_was_injected_before(pre.log@, pre.log@.len() as int, queue2[k])
  } by {
    let r = local.queue()[k];
    assert(pre.task_slab@.contains(r));
    if k < before.len() { assert(r == before[k]); } else { assert(r == joined[k - before.len()]); }
    live_unfinished(pre, queue, r);
  }
  assert forall |k: int| 0 <= k < queue2.len() implies
    tid_was_injected_before(pre.log@, pre.log@.len() as int, queue2[k]) by {
    assert(pre.live_map@.contains_key(local.queue()[k]));
  }
}

/// Logging an event that neither polls nor injects a task keeps the invariant, if it names the
/// tasks that joined. `local` is the real queue after the event.
pub proof fn inv_after_event(pre: Executor, post: Executor, e: ExecutorEvent, local: Joins)
  requires
    pre.inv(),
    local.extends(pre.local@.value()),
    pre.task_slab.contains_all(local.queue()),
    post.same_tasks(pre),
    post.turn == pre.turn,
    post.local@.instance_id() == pre.local@.instance_id(),
    post.deferred@.instance_id() == pre.deferred@.instance_id(),
    post.is_awake(),
    post.sleep@@.n_over == pre.sleep@@.n_over + if is_park(e) { 1nat } else { 0 },
    post.log@ == pre.log@.push(e),
    pre.names(local.since(pre.local@.value())) == if is_drain(e) { get_drain_task_ids(e) } else { get_joined(e) },
    !is_poll_task(e),
    !(is_pop_injection(e) && get_pop_injection_task(e).is_some()),
  ensures
    post.inv_at(local, post.queue()),
    post.queue() == pre.queue() + pre.names(local.since(pre.local@.value())),
{
  n_parks_after_push(pre.log@, e);
  let queue = pre.queue() + pre.names(local.since(pre.local@.value()));
  queue_ok_extended(pre, local, pre.queue());
  fifo_queue_prefix_preserved(pre.log@, post.log@, pre.log@.len() as int);
  assert(post.queue() =~= queue);
  slab_inv_preserved_by_non_slab_event(pre.live_tasks(), pre.log@, post.log@);
  e4_preserved_by_non_poll_push(pre.log@, post.log@);
  data_inv_preserved_by_extension(pre.log@, post.log@, queue);
  assert forall |g: TID| #[trigger] tid_was_injected_before(post.log@, post.log@.len() as int, g) implies
    g < post.ids@.next() by { injected_after_push(pre.log@, e, g); }
}

/// As `inv_after_event`, for an event during which no task joined.
pub proof fn inv_after_quiet_event(pre: Executor, post: Executor, e: ExecutorEvent)
  requires
    pre.inv(),
    post.same_tasks(pre),
    post.same_queues(pre),
    post.log@ == pre.log@.push(e),
    get_joined(e) == Seq::<TID>::empty(),
    !is_poll_task(e) && !is_drain(e) && !is_park(e),
    !(is_pop_injection(e) && get_pop_injection_task(e).is_some()),
  ensures
    post.inv(),
    post.queue() == pre.queue(),
{
  let local = pre.local@.value();
  assert(local.since(local) =~= Seq::empty());
  assert(local.queue() =~= local.queue() + local.since(local));
  assert(pre.names(local.since(local)) =~= Seq::empty());
  inv_after_event(pre, post, e, local);
  assert(post.queue() =~= pre.queue());
}

/// As `inv_after_event`, for `Wakes` or no event at all.
pub proof fn inv_after_wakes(pre: Executor, post: Executor, local: Joins)
  requires
    pre.inv(),
    local.extends(pre.local@.value()),
    pre.task_slab.contains_all(local.queue()),
    post.same_tasks(pre),
    post.turn == pre.turn,
    post.local@.instance_id() == pre.local@.instance_id(),
    post.deferred@.instance_id() == pre.deferred@.instance_id(),
    post.is_awake(),
    post.sleep@@.n_over == pre.sleep@@.n_over,
    post.log@ == with_wakes(pre.log@, pre.names(local.since(pre.local@.value()))),
  ensures
    post.inv_at(local, post.queue()),
    post.queue() == pre.queue() + pre.names(local.since(pre.local@.value())),
{
  if post.log@ == pre.log@ {
    queue_ok_extended(pre, local, pre.queue());
    assert(pre.names(local.since(pre.local@.value())).len() == 0);
    assert(pre.queue() + pre.names(local.since(pre.local@.value())) =~= pre.queue());
  } else {
    inv_after_event(pre, post, post.log@.last(), local);
  }
}

/// Accepting a task under exec ID `r` and the next ghost ID keeps the invariant. `local` is the
/// real queue before `r` joined.
pub proof fn inv_after_injection(pre: Executor, post: Executor, local: Joins, r: TID)
  requires
    pre.inv_at(local, pre.queue()),
    post.local@.value() == local.push(r),
    post.local@.instance_id() == pre.local@.instance_id(),
    post.deferred@.instance_id() == pre.deferred@.instance_id(),
    post.is_awake(),
    post.sleep@@.n_over == pre.sleep@@.n_over,
    !pre.task_slab@.contains(r),
    post.log@ == pre.log@.push(ExecutorEvent::Outbound(OutboundCall::PopInjection {
      task: Some(TaskView { id: pre.ids@.next() }) })),
    post.task_slab.wf(),
    post.task_slab.ids() == pre.task_slab.ids(),
    post.wake_ctx == pre.wake_ctx,
    post.turn@.id() == pre.turn@.id(),
    forall |x: TID| #[trigger] post.task_slab@.contains(x) <==> x == r || pre.task_slab@.contains(x),
    post.live_map@ == pre.live_map@.insert(r, pre.ids@.next()),
    post.ids@.next() == pre.ids@.next() + 1,
    post.turn@@ == Set::<nat>::empty(),
  ensures
    post.inv(),
    post.queue() == pre.queue().push(pre.ids@.next()),
{
  n_parks_after_push(pre.log@, post.log@.last());
  let g = pre.ids@.next();
  let e = post.log@.last();
  not_injected_implies_not_ready(pre.log@, g);
  slab_inv_preserved_by_injection(pre.live_tasks(), pre.log@, post.log@, g, TaskView { id: g });
  assert forall |x: TID| post.live_tasks().contains_key(x) <==> x == g || pre.live_tasks().contains_key(x) by {
    if x == g { assert(post.live_map@.contains_key(r)); }
    if pre.live_tasks().contains_key(x) {
      let y = choose |y: TID| #[trigger] pre.live_map@.contains_key(y) && pre.live_map@[y] == x;
      assert(post.live_map@.contains_key(y));
    }
  }
  assert forall |x: TID| #[trigger] pre.live_map@.contains_key(x) implies pre.live_map@[x] < g by {
    assert(pre.live_tasks().contains_key(pre.live_map@[x]));
  }
  assert(post.live_tasks() =~= pre.live_tasks().insert(g, TaskView { id: g }));
  e4_preserved_by_non_poll_push(pre.log@, post.log@);
  assert forall |x: TID| #[trigger] tid_was_injected_before(post.log@, post.log@.len() as int, x) implies
    x < post.ids@.next() by { injected_after_push(pre.log@, e, x); }
  fifo_queue_prefix_preserved(pre.log@, post.log@, pre.log@.len() as int);
  data_inv_preserved_by_extension(pre.log@, post.log@, pre.queue());
  assert(is_pop_injection_at(post.log@, pre.log@.len() as int));
  assert(tid_was_injected_before(post.log@, post.log@.len() as int, g));
  assert(local.push(r).queue() =~= local.queue().push(r));
}

/// Logging a poll that uses up the queue entries before `queue` keeps the
/// invariant, if the task leaves the slab exactly when it returns `Ready` and `e` names the
/// tasks that joined.
pub proof fn inv_after_poll(pre: Executor, post: Executor, p: IdPair, e: ExecutorEvent, queue: Seq<TID>)
  requires
    pre.inv_with(queue),
    pre.is_live(p),
    queue == drop_n(pre.queue(), get_poll_consumed(e)),
    post.log@ == pre.log@.push(e),
    is_poll_task(e),
    get_poll_task_id(e) == p.ghost_id@,
    post.task_slab.wf(),
    post.task_slab.ids() == pre.task_slab.ids(),
    post.wake_ctx == pre.wake_ctx,
    post.turn@.id() == pre.turn@.id(),
    post.ids == pre.ids,
    post.turn@@ == Set::<nat>::empty(),
    post.local@.instance_id() == pre.local@.instance_id(),
    post.deferred@.instance_id() == pre.deferred@.instance_id(),
    post.is_awake(),
    post.sleep@@.n_over == pre.sleep@@.n_over,
    post.local@.value().extends(pre.local@.value()),
    post.task_slab.contains_all(post.local@.value().queue()),
    get_joined(e) == pre.names(post.local@.value().since(pre.local@.value())),
    get_poll_result(e) == PollResult::<()>::Pending && post.live_map@ == pre.live_map@
      || get_poll_result(e) == PollResult::<()>::Ready(()) && post.live_map@ == pre.live_map@.remove(p.exec_id@),
    forall |x: TID| #![trigger post.task_slab@.contains(x)] #![trigger post.live_map@.contains_key(x)]
      post.task_slab@.contains(x) <==> post.live_map@.contains_key(x),
  ensures
    post.inv(),
    !tid_is_invalid(post.log@, pre.log@.len() as int, p.ghost_id@),
{
  n_parks_after_push(pre.log@, e);
  let g = p.ghost_id@;
  let n = pre.log@.len() as int;
  assert(pre.live_tasks().contains_key(g));
  if get_poll_result(e) == PollResult::<()>::Pending {
    slab_inv_preserved_by_poll_pending(pre.live_tasks(), pre.log@, post.log@, g, TaskView { id: g });
    assert(post.live_tasks() =~= pre.live_tasks().remove(g).insert(g, TaskView { id: g }));
  } else {
    assert(post.live_tasks() =~= pre.live_tasks().remove(g));
    assert(post.log@[n] == e);
    assert forall |x: TID| tid_returned_ready_before(post.log@, n + 1, x) <==>
      x == g || tid_returned_ready_before(pre.log@, n, x) by {
      if tid_returned_ready_before(pre.log@, n, x) {
        let j = choose |j: int| #![trigger pre.log@[j]] 0 <= j < n && is_poll_task_at(pre.log@, j)
          && get_poll_task_id(pre.log@[j]) == x && get_poll_result(pre.log@[j]) == PollResult::<()>::Ready(());
        assert(post.log@[j] == pre.log@[j]);
      }
    }
    assert forall |x: TID| post.live_tasks().contains_key(x) <==>
      tid_was_injected_before(post.log@, n + 1, x) && !tid_returned_ready_before(post.log@, n + 1, x) by {
      injected_after_push(pre.log@, e, x);
      assert(pre.live_tasks().contains_key(x) <==>
        tid_was_injected_before(pre.log@, n, x) && !tid_returned_ready_before(pre.log@, n, x));
    }
  }
  assert(pre.task_slab.contains_all(post.local@.value().queue())) by {
    assert forall |i: int| 0 <= i < post.local@.value().queue().len() implies
      pre.task_slab@.contains(#[trigger] post.local@.value().queue()[i]) by {
      assert(post.live_map@.contains_key(post.local@.value().queue()[i]));
    }
  }
  queue_ok_extended(pre, post.local@.value(), queue);
  data_inv_preserved_by_extension(pre.log@, post.log@, queue + get_joined(e));
  e4_witness_survives_extension(pre.log@, post.log@, n, g);
  e4_preserved_by_good_poll_push(pre.log@, post.log@);
  fifo_queue_prefix_preserved(pre.log@, post.log@, n);
  assert forall |x: TID| #[trigger] tid_was_injected_before(post.log@, post.log@.len() as int, x) implies
    x < post.ids@.next() by { injected_after_push(pre.log@, e, x); }
}

}
