use vstd::prelude::*;
use crate::spec::log::*;
use crate::spec::fifo_queue::*;
use crate::types::TID;

verus! {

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

/// With no PollTask in [i, j), the queue only grows.
pub proof fn queue_grows_without_poll(l: Log, i: int, j: int)
  requires
    0 <= i <= j <= l.len(),
    forall |k: int| i <= k < j ==> !is_poll_task(#[trigger] l[k]),
  ensures
    fifo_queue_at(l, i).len() <= fifo_queue_at(l, j).len(),
  decreases j - i,
{
  if i < j {
    queue_grows_without_poll(l, i, j - 1);
  }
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
    is_fifo_head_at(post, poll_pos, task_tid),
    forall |k: int| pre.len() as int <= k < mid.len() as int ==>
      !is_poll_task(mid[k]),
    forall |i: int| entry_len <= i < pre.len() as int &&
      is_poll_task_at(pre, i) ==>
      is_fifo_head_at(pre, i, get_poll_task_id(pre[i])),
  ensures
    forall |i: int| entry_len <= i < post.len() as int &&
      is_poll_task_at(post, i) ==>
      is_fifo_head_at(post, i, get_poll_task_id(post[i])),
{
  assert forall |i: int| entry_len <= i < post.len() as int &&
    is_poll_task_at(post, i) implies
    is_fifo_head_at(post, i, get_poll_task_id(post[i]))
  by {
    if i < pre.len() as int {
      assert(pre[i] == post[i]);
      assert(is_poll_task_at(pre, i));
      assert(is_fifo_head_at(pre, i, get_poll_task_id(pre[i])));
      fifo_queue_prefix_preserved(pre, post, i);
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
      is_fifo_head_at(pre, i, get_poll_task_id(pre[i])),
    forall |k: int| pre.len() as int <= k < post.len() as int ==>
      !is_poll_task(post[k]),
  ensures
    forall |i: int| entry_len <= i < post.len() as int &&
      is_poll_task_at(post, i) ==>
      is_fifo_head_at(post, i, get_poll_task_id(post[i])),
{
  assert forall |i: int| entry_len <= i < post.len() as int &&
    is_poll_task_at(post, i) implies
    is_fifo_head_at(post, i, get_poll_task_id(post[i]))
  by {
    if i < pre.len() as int {
      assert(pre[i] == post[i]);
      assert(is_poll_task_at(pre, i));
      assert(is_fifo_head_at(pre, i, get_poll_task_id(pre[i])));
      fifo_queue_prefix_preserved(pre, post, i);
    }
  }
}

}
