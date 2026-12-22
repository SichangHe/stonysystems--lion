use vstd::prelude::*;
use crate::types::{TID, PollResult};
#[cfg(verus_keep_ghost)]
use crate::invariants::valid_task_polling::tid_returned_ready_before;
use crate::log::*;
use crate::events::*;

verus! {

// FIFO queue model: the sequence of task IDs that have entered (via
// PopInjection-with-Some or Drain) and not yet used up by a poll.

/// s without its first n elements.
pub open spec fn drop_n(s: Seq<TID>, n: nat) -> Seq<TID> {
  if n <= s.len() { s.subrange(n as int, s.len() as int) } else { Seq::empty() }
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
    if is_pop_injection(e) && get_pop_injection_task(e).is_some() {
      // Task enters from Injection Queue
      prev_queue.push(get_pop_injection_task(e).unwrap().id)
    } else if is_drain(e) {
      // Tasks enter from Drain (ReactorWake/TaskWake/Deferred)
      let tids = get_drain_task_ids(e);
      prev_queue + tids
    } else if is_poll_task(e) {
      // The poll used up its first `consumed` entries.
      drop_n(prev_queue, get_poll_consumed(e))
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

/// A PollTask of tid at log index i that uses up c queue entries is valid:
/// c >= 1, all but the last used-up entry belong to finished tasks, and the last
/// is tid's own entry or a finished task's entry (a run through a stale entry).
pub open spec fn poll_ok_at(l: Log, i: int, tid: TID, c: nat) -> bool {
  let q = fifo_queue_at(l, i);
  &&& 1 <= c <= q.len()
  &&& forall |k: int| 0 <= k < c - 1 ==>
        tid_returned_ready_before(l, i, #[trigger] q[k])
  &&& (q[c - 1] == tid ||
        tid_returned_ready_before(l, i, q[c - 1]))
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
  let q = fifo_queue_at(pre, i);
  assert forall |k: int| 0 <= k < c - 1 implies tid_returned_ready_before(post, i, #[trigger] q[k]) by {
    returned_ready_prefix(pre, post, i, q[k]);
  }
  returned_ready_prefix(pre, post, i, q[c - 1]);
}

pub proof fn returned_ready_prefix(pre: Log, post: Log, i: int, t: TID)
  requires
    pre.len() <= post.len(),
    pre =~= post.subrange(0, pre.len() as int),
    0 <= i <= pre.len(),
  ensures
    tid_returned_ready_before(pre, i, t) == tid_returned_ready_before(post, i, t),
{
  if tid_returned_ready_before(pre, i, t) {
    let j = choose |j: int| 0 <= j < i && is_poll_task_at(pre, j) &&
      get_poll_task_id(pre[j]) == t && get_poll_result(pre[j]) == PollResult::<()>::Ready(());
    assert(post[j] == pre[j]);
  }
  if tid_returned_ready_before(post, i, t) {
    let j = choose |j: int| 0 <= j < i && is_poll_task_at(post, j) &&
      get_poll_task_id(post[j]) == t && get_poll_result(post[j]) == PollResult::<()>::Ready(());
    assert(post[j] == pre[j]);
  }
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
  let q = fifo_queue_at(pre, i);
  if has_live_entry(pre, i) {
    let k = choose |k: int| 0 <= k < q.len() && !tid_returned_ready_before(pre, i, #[trigger] q[k]);
    returned_ready_prefix(pre, post, i, q[k]);
  }
  if has_live_entry(post, i) {
    let k = choose |k: int| 0 <= k < q.len() && !tid_returned_ready_before(post, i, #[trigger] q[k]);
    returned_ready_prefix(pre, post, i, q[k]);
  }
}

}
