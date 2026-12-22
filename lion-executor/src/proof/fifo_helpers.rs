use vstd::prelude::*;
use crate::spec::log::*;
use crate::spec::fifo_queue::*;
use crate::types::{TID, PollResult};
#[cfg(verus_keep_ghost)]
use lion_executor_spec::invariants::valid_task_polling::tid_returned_ready_before;

verus! {

pub proof fn fifo_queue_noop_event(l: Log, i: int)
  requires
    0 < i <= l.len(),
    !is_pop_injection(l[i - 1]) || !get_pop_injection_task(l[i - 1]).is_some(),
    !is_drain(l[i - 1]),
    !is_poll_task(l[i - 1]),
  ensures
    fifo_queue_at(l, i) == fifo_queue_at(l, i - 1),
{
}

pub proof fn fifo_queue_after_push_injection(l: Log, i: int, tid: TID)
  requires
    0 < i <= l.len(),
    is_pop_injection(l[i - 1]),
    get_pop_injection_task(l[i - 1]).is_some(),
    get_pop_injection_task(l[i - 1]).unwrap().id == tid,
  ensures
    fifo_queue_at(l, i) == fifo_queue_at(l, i - 1).push(tid),
{
}

pub proof fn fifo_queue_after_drain(l: Log, i: int)
  requires
    0 < i <= l.len(),
    is_drain(l[i - 1]),
  ensures
    fifo_queue_at(l, i) == fifo_queue_at(l, i - 1) + get_drain_task_ids(l[i - 1]),
{
}

pub proof fn fifo_queue_after_poll(l: Log, i: int)
  requires
    0 < i <= l.len(),
    is_poll_task(l[i - 1]),
  ensures
    fifo_queue_at(l, i) == drop_n(fifo_queue_at(l, i - 1), get_poll_consumed(l[i - 1])),
{
}

// With no PollTask in [i, j), the queue only grows and nothing finishes, so a
// live entry at i is still a live entry at j.
pub proof fn has_live_entry_no_poll(l: Log, i: int, j: int)
  requires
    0 <= i <= j <= l.len(),
    forall |k: int| i <= k < j ==> !is_poll_task(#[trigger] l[k]),
    has_live_entry(l, i),
  ensures
    has_live_entry(l, j),
  decreases j - i,
{
  if i < j {
    has_live_entry_no_poll(l, i, j - 1);
    let q = fifo_queue_at(l, j - 1);
    let q2 = fifo_queue_at(l, j);
    let k = choose |k: int| 0 <= k < q.len() && !tid_returned_ready_before(l, j - 1, #[trigger] q[k]);
    assert(q2.len() >= q.len() && q2[k] == q[k]);
    if tid_returned_ready_before(l, j, q[k]) {
      let m = choose |m: int| 0 <= m < j && is_poll_task_at(l, m) &&
        get_poll_task_id(l[m]) == q[k] && get_poll_result(l[m]) == PollResult::<()>::Ready(());
      assert(m < j - 1);
    }
  }
}

pub proof fn fifo_queue_after_failed_injection(l: Log, i: int)
  requires
    0 < i <= l.len(),
    is_pop_injection(l[i - 1]),
    !get_pop_injection_task(l[i - 1]).is_some(),
  ensures
    fifo_queue_at(l, i) == fifo_queue_at(l, i - 1),
{
}

pub proof fn fifo_head_preserved_after_poll(
  pre: Log,
  mid: Log,
  post: Log,
  entry_len: int,
  poll_pos: int,
  task_tid: TID,
)
  requires
    0 <= entry_len,
    entry_len <= pre.len(),
    pre.len() <= mid.len(),
    mid.len() == poll_pos,
    post.len() == mid.len() + 1,
    pre =~= post.subrange(0, pre.len() as int),
    mid =~= post.subrange(0, mid.len() as int),
    is_poll_task_at(post, poll_pos),
    get_poll_task_id(post[poll_pos]) == task_tid,
    poll_ok_at(post, poll_pos, task_tid, get_poll_consumed(post[poll_pos])),
    forall |k: int| pre.len() as int <= k < mid.len() as int ==>
      !is_poll_task(mid[k]),
    forall |i: int| entry_len <= i < pre.len() as int &&
      is_poll_task_at(pre, i) ==>
      poll_ok_at(pre, i, get_poll_task_id(pre[i]), get_poll_consumed(pre[i])),
  ensures
    forall |i: int| entry_len <= i < post.len() as int &&
      is_poll_task_at(post, i) ==>
      poll_ok_at(post, i, get_poll_task_id(post[i]), get_poll_consumed(post[i])),
{
  assert forall |i: int| entry_len <= i < post.len() as int &&
    is_poll_task_at(post, i) implies
    poll_ok_at(post, i, get_poll_task_id(post[i]), get_poll_consumed(post[i]))
  by {
    if i < pre.len() as int {
      assert(pre[i] == post[i]);
      assert(is_poll_task_at(pre, i));
      assert(poll_ok_at(pre, i, get_poll_task_id(pre[i]), get_poll_consumed(pre[i])));
      poll_ok_prefix(pre, post, i, get_poll_task_id(pre[i]), get_poll_consumed(pre[i]));
    } else if i < mid.len() as int {
      assert(mid[i] == post[i]);
      assert(!is_poll_task(mid[i]));
      assert(false);
    } else {
      assert(i == poll_pos);
    }
  }
}

pub proof fn fifo_head_preserved_no_new_polls(
  pre: Log,
  post: Log,
  entry_len: int,
)
  requires
    0 <= entry_len,
    entry_len <= pre.len(),
    pre.len() <= post.len(),
    pre =~= post.subrange(0, pre.len() as int),
    forall |i: int| entry_len <= i < pre.len() as int &&
      is_poll_task_at(pre, i) ==>
      poll_ok_at(pre, i, get_poll_task_id(pre[i]), get_poll_consumed(pre[i])),
    forall |k: int| pre.len() as int <= k < post.len() as int ==>
      !is_poll_task(post[k]),
  ensures
    forall |i: int| entry_len <= i < post.len() as int &&
      is_poll_task_at(post, i) ==>
      poll_ok_at(post, i, get_poll_task_id(post[i]), get_poll_consumed(post[i])),
{
  assert forall |i: int| entry_len <= i < post.len() as int &&
    is_poll_task_at(post, i) implies
    poll_ok_at(post, i, get_poll_task_id(post[i]), get_poll_consumed(post[i]))
  by {
    if i < pre.len() as int {
      assert(pre[i] == post[i]);
      assert(is_poll_task_at(pre, i));
      assert(poll_ok_at(pre, i, get_poll_task_id(pre[i]), get_poll_consumed(pre[i])));
      poll_ok_prefix(pre, post, i, get_poll_task_id(pre[i]), get_poll_consumed(pre[i]));
    }
  }
}

}
