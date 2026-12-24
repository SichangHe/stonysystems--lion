use vstd::prelude::*;
use crate::types::{TID, PollResult};
#[cfg(verus_keep_ghost)]
use crate::invariants::valid_task_polling::tid_returned_ready_before;
use crate::log::*;
use crate::events::*;

verus! {

// Model of the queue: the task IDs that joined it and were neither used up by a poll nor stolen yet.

/// s without its first n elements.
pub open spec fn drop_n(s: Seq<TID>, n: nat) -> Seq<TID> {
  if n <= s.len() { s.subrange(n as int, s.len() as int) } else { Seq::empty() }
}

/// What an event of the queue does to it.
pub open spec fn queue_after(q: Seq<TID>, e: QueueEvent) -> Seq<TID> {
  match e {
    QueueEvent::Joined(j) => q.push(j.id),
    QueueEvent::StolenBy { ids, .. } => drop_n(q, ids.len()),
    QueueEvent::StolenFrom { ids, .. } => drop_n(ids, 1) + q,
    QueueEvent::FoundEmpty => q,
  }
}

// Compute the FIFO queue state at position i by scanning log [0, i)
pub open spec fn fifo_queue_at(l: Log, i: int) -> Seq<TID>
  decreases i
{
  if i <= 0 {
    Seq::empty()
  } else {
    let prev_queue = fifo_queue_at(l, i - 1);
    let e = l[i - 1];
    if is_poll_task(e) {
      // The poll used up the first `consumed` entries.
      drop_n(prev_queue, get_poll_consumed(e))
    } else if let ExecutorEvent::Queue(q) = e {
      queue_after(prev_queue, q)
    } else {
      prev_queue
    }
  }
}

/// The queue holds an entry of a task that has not finished (entries of
/// finished tasks are stale and may be skipped without a poll).
pub open spec fn has_live_entry(l: Log, i: int) -> bool {
  let q = fifo_queue_at(l, i);
  exists |k: int| 0 <= k < q.len() &&
    !tid_returned_ready_before(l, i, #[trigger] q[k])
}

/// The event before i says that the worker stole some tasks, and tid is the first of them. So tid is polled next, and was never in this
/// worker's queue.
pub open spec fn just_stolen(l: Log, i: int, tid: TID) -> bool {
  0 < i <= l.len() && (l[i - 1] matches ExecutorEvent::Queue(QueueEvent::StolenFrom { ids, .. }) && ids.len() > 0 && ids[0] == tid)
}

/// A poll of a task that the worker just stole uses up no entry. Any other
/// PollTask of tid at log index i that uses up c queue entries is valid:
/// c >= 1, all but the last used-up entry belong to finished tasks, and the last
/// is tid's own entry or a finished task's entry (a run through a stale entry).
pub open spec fn poll_ok_at(l: Log, i: int, tid: TID, c: nat) -> bool {
  if c == 0 {
    just_stolen(l, i, tid)
  } else {
    let q = fifo_queue_at(l, i);
    &&& c <= q.len()
    &&& forall |k: int| 0 <= k < c - 1 ==>
          tid_returned_ready_before(l, i, #[trigger] q[k])
    &&& (q[c - 1] == tid ||
          tid_returned_ready_before(l, i, q[c - 1]))
  }
}

pub open spec fn fifo_queue_matches(l: Log, queue: Seq<TID>) -> bool {
  fifo_queue_at(l, l.len() as int) == queue
}

pub proof fn fifo_queue_prefix_preserved(old_log: Log, new_log: Log, i: int)
  requires
    old_log.len() <= new_log.len(),
    old_log =~= new_log.subrange(0, old_log.len() as int),
    0 <= i <= old_log.len(),
  ensures
    fifo_queue_at(old_log, i) == fifo_queue_at(new_log, i),
  decreases i,
{
  if i <= 0 {
  } else {
    fifo_queue_prefix_preserved(old_log, new_log, i - 1);
    assert(old_log[i - 1] == new_log[i - 1]);
  }
}

/// poll_ok_at at index i only reads the log before i.
pub proof fn poll_ok_prefix(pre: Log, post: Log, i: int, tid: TID, c: nat)
  requires
    pre.len() <= post.len(),
    pre =~= post.subrange(0, pre.len() as int),
    0 <= i <= pre.len(),
    poll_ok_at(pre, i, tid, c),
  ensures
    poll_ok_at(post, i, tid, c),
{
  fifo_queue_prefix_preserved(pre, post, i);
  assert forall |t: TID| #[trigger] tid_returned_ready_before(pre, i, t) == tid_returned_ready_before(post, i, t) by {
    returned_ready_prefix(pre, post, i, t);
  }
}

pub proof fn returned_ready_prefix(pre: Log, post: Log, i: int, t: TID)
  requires
    pre.len() <= post.len(),
    pre =~= post.subrange(0, pre.len() as int),
    0 <= i <= pre.len(),
  ensures
    tid_returned_ready_before(pre, i, t) == tid_returned_ready_before(post, i, t),
{
  assert forall |j: int| 0 <= j < i implies pre[j] == post[j] by {}
}

/// has_live_entry at index i only reads the log before i.
pub proof fn has_live_entry_prefix(pre: Log, post: Log, i: int)
  requires
    pre.len() <= post.len(),
    pre =~= post.subrange(0, pre.len() as int),
    0 <= i <= pre.len(),
  ensures
    has_live_entry(pre, i) == has_live_entry(post, i),
{
  fifo_queue_prefix_preserved(pre, post, i);
  assert forall |t: TID| #[trigger] tid_returned_ready_before(pre, i, t) == tid_returned_ready_before(post, i, t) by {
    returned_ready_prefix(pre, post, i, t);
  }
}

}
