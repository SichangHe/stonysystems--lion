use crate::proof::fifo_helpers::*;
use crate::proof::helpers::*;
use crate::proof::invariants::*;
use crate::spec::fifo_queue::*;
use crate::spec::log::*;
use crate::types::{IdPair, PollResult, TaskKey, TaskView, TID};
use super::Executor;
use vstd::prelude::*;

verus! {

impl Executor {
  /// The live tasks as the log names them: one entry per live ghost ID.
  pub open spec fn live_tasks(self) -> IMap<TID, TaskView> {
    IMap::new(
      |g: TID| exists |r: TaskKey| #[trigger] self.live_map@.contains_key(r) && self.live_map@[r] == g,
      |g: TID| TaskView { id: g },
    )
  }

  /// `p` names a live task under its current ghost ID, whose ticket the queue gave out.
  pub open spec fn is_live(self, p: IdPair) -> bool {
    &&& self.live_map@.contains_key(p.exec_id@) && self.live_map@[p.exec_id@] == p.ghost_id@
    &&& !self.local_queue@.contains(p.exec_id@)
    &&& self.local_queue.has_turn(p.exec_id@) && p.exec_id.holder() == self.local_queue.holder()
  }

  /// The FIFO queue of ghost IDs that the log implies.
  pub open spec fn queue(self) -> Seq<TID> {
    fifo_queue_at(self.log@, self.log@.len() as int)
  }

  /// `local_queue` holds the exec IDs of the tasks in `queue`, all of them live.
  pub open spec fn queue_ok(self, queue: Seq<TID>) -> bool {
    &&& self.local_queue.wf(self.task_slab)
    &&& self.local_queue@.len() == queue.len()
    &&& forall |k: int| 0 <= k < queue.len() ==> {
      &&& self.live_map@.contains_key(#[trigger] self.local_queue@[k])
      &&& self.live_map@[self.local_queue@[k]] == queue[k]
    }
  }

  /// `inv`, with `queue` in place of the queue the log implies. They differ
  /// between a change to `local_queue` and the log event that records it.
  pub open spec fn inv_with(self, queue: Seq<TID>) -> bool {
    &&& self.task_slab.wf()
    &&& self.task_slab.ids() == self.wake_ctx.ids()
    &&& self.local_queue.holder() == Some(self.wake_ctx.ids().local)
    &&& forall |r: TaskKey| #![trigger self.live_map@.contains_key(r)] #![trigger self.task_slab@.contains(r)]
          self.live_map@.contains_key(r) <==> self.task_slab@.contains(r)
    &&& forall |r1: TaskKey, r2: TaskKey| #[trigger] self.live_map@.contains_key(r1)
          && #[trigger] self.live_map@.contains_key(r2)
          && self.live_map@[r1] == self.live_map@[r2] ==> r1 == r2
    &&& slab_matches_log(self.live_tasks(), self.log@)
    &&& forall |g: TID| #[trigger] tid_was_injected_before(self.log@, self.log@.len() as int, g) ==>
          g < self.ids@.next()
    &&& inv_valid_task_polling(self.log@)
    &&& all_queue_tids_injected(self.log@, queue)
    &&& self.queue_ok(queue)
  }

  /// Holds between any two steps of the executor.
  pub open spec fn inv(self) -> bool {
    self.inv_with(self.queue()) && self.local_queue.no_turn()
  }

  /// The set of live tasks and their IDs did not change.
  pub open spec fn same_tasks(self, old: Self) -> bool {
    &&& self.task_slab == old.task_slab
    &&& self.live_map == old.live_map
    &&& self.ids == old.ids
    &&& self.wake_ctx == old.wake_ctx
  }

  /// One `Drain` event from `source` was logged and its tasks joined the queue.
  pub open spec fn drained(self, old: Self, source: DrainSource) -> bool {
    &&& self.inv()
    &&& self.same_tasks(old)
    &&& exists |task_ids: Seq<TID>| {
      &&& self.log@ == old.log@.push(ExecutorEvent::Outbound(OutboundCall::Drain { source, task_ids }))
      &&& self.queue() == old.queue() + task_ids
      &&& self.local_queue@.len() == old.local_queue@.len() + task_ids.len()
    }
  }
}

/// A live task was injected and has not finished.
pub proof fn live_unfinished(s: Executor, queue: Seq<TID>, r: TaskKey)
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

/// Logging an event that neither polls nor injects a task keeps the invariant.
/// `queue` is the queue after the event.
pub proof fn inv_after_event(pre: Executor, post: Executor, e: ExecutorEvent, queue: Seq<TID>)
  requires
    pre.inv_with(queue),
    pre.local_queue.no_turn(),
    queue == if is_drain(e) { pre.queue() + get_drain_task_ids(e) } else { pre.queue() },
    post.same_tasks(pre),
    post.local_queue == pre.local_queue,
    post.log@ == pre.log@.push(e),
    !is_poll_task(e),
    !(is_pop_injection(e) && get_pop_injection_task(e).is_some()),
  ensures
    post.inv(),
    post.queue() == queue,
{
  fifo_queue_prefix_preserved(pre.log@, post.log@, pre.log@.len() as int);
  slab_inv_preserved_by_non_slab_event(pre.live_tasks(), pre.log@, post.log@);
  e4_preserved_by_non_poll_push(pre.log@, post.log@);
  data_inv_preserved_by_extension(pre.log@, post.log@, queue);
  assert forall |g: TID| #[trigger] tid_was_injected_before(post.log@, post.log@.len() as int, g) implies
    g < post.ids@.next() by { injected_after_push(pre.log@, e, g); }
}

/// Accepting a task under exec ID `r` and the next ghost ID keeps the invariant.
pub proof fn inv_after_injection(pre: Executor, post: Executor, r: TaskKey)
  requires
    pre.inv(),
    !pre.task_slab@.contains(r),
    post.log@ == pre.log@.push(ExecutorEvent::Outbound(OutboundCall::PopInjection {
      task: Some(TaskView { id: pre.ids@.next() }) })),
    post.task_slab.wf(),
    post.task_slab.ids() == pre.task_slab.ids(),
    post.wake_ctx == pre.wake_ctx,
    post.local_queue.holder() == pre.local_queue.holder(),
    forall |x: TaskKey| #[trigger] post.task_slab@.contains(x) <==> x == r || pre.task_slab@.contains(x),
    post.live_map@ == pre.live_map@.insert(r, pre.ids@.next()),
    post.ids@.next() == pre.ids@.next() + 1,
    post.local_queue.wf(post.task_slab),
    post.local_queue.no_turn(),
    post.local_queue@ == pre.local_queue@.push(r),
  ensures
    post.inv(),
    post.queue() == pre.queue().push(pre.ids@.next()),
{
  let g = pre.ids@.next();
  let e = post.log@.last();
  not_injected_implies_not_ready(pre.log@, g);
  slab_inv_preserved_by_injection(pre.live_tasks(), pre.log@, post.log@, g, TaskView { id: g });
  assert forall |x: TID| post.live_tasks().contains_key(x) <==> x == g || pre.live_tasks().contains_key(x) by {
    if x == g { assert(post.live_map@.contains_key(r)); }
    if pre.live_tasks().contains_key(x) {
      let y = choose |y: TaskKey| #[trigger] pre.live_map@.contains_key(y) && pre.live_map@[y] == x;
      assert(post.live_map@.contains_key(y));
    }
  }
  assert forall |x: TaskKey| #[trigger] pre.live_map@.contains_key(x) implies pre.live_map@[x] < g by {
    live_unfinished(pre, pre.queue(), x);
  }
  assert(post.live_tasks() =~= pre.live_tasks().insert(g, TaskView { id: g }));
  e4_preserved_by_non_poll_push(pre.log@, post.log@);
  assert forall |x: TID| #[trigger] tid_was_injected_before(post.log@, post.log@.len() as int, x) implies
    x < post.ids@.next() by { injected_after_push(pre.log@, e, x); }
  fifo_queue_prefix_preserved(pre.log@, post.log@, pre.log@.len() as int);
  data_inv_preserved_by_extension(pre.log@, post.log@, pre.queue());
}

/// Logging a poll of the head of the queue keeps the invariant, if the task leaves the
/// slab exactly when it returns `Ready`.
pub proof fn inv_after_poll(pre: Executor, post: Executor, p: IdPair, e: ExecutorEvent)
  requires
    pre.queue().len() > 0 && pre.queue()[0] == p.ghost_id@,
    pre.inv_with(pre.queue().drop_first()),
    pre.is_live(p),
    post.log@ == pre.log@.push(e),
    is_poll_task(e),
    get_poll_task_id(e) == p.ghost_id@,
    post.task_slab.wf(),
    post.task_slab.ids() == pre.task_slab.ids(),
    post.wake_ctx == pre.wake_ctx,
    post.local_queue.holder() == pre.local_queue.holder(),
    post.ids == pre.ids,
    post.local_queue.wf(post.task_slab),
    post.local_queue.no_turn(),
    post.local_queue@ == pre.local_queue@,
    get_poll_result(e) == PollResult::<()>::Pending && post.live_map@ == pre.live_map@
      || get_poll_result(e) == PollResult::<()>::Ready(()) && post.live_map@ == pre.live_map@.remove(p.exec_id@),
    forall |x: TaskKey| #![trigger post.task_slab@.contains(x)] #![trigger post.live_map@.contains_key(x)]
      post.task_slab@.contains(x) <==> post.live_map@.contains_key(x),
  ensures
    post.inv(),
    !tid_is_invalid(post.log@, pre.log@.len() as int, p.ghost_id@),
{
  let g = p.ghost_id@;
  let queue = pre.queue().drop_first();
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
  data_inv_preserved_by_extension(pre.log@, post.log@, queue);
  e4_witness_survives_extension(pre.log@, post.log@, n, g);
  e4_preserved_by_good_poll_push(pre.log@, post.log@);
  fifo_queue_prefix_preserved(pre.log@, post.log@, n);
  assert forall |x: TID| #[trigger] tid_was_injected_before(post.log@, post.log@.len() as int, x) implies
    x < post.ids@.next() by { injected_after_push(pre.log@, e, x); }
}

}
