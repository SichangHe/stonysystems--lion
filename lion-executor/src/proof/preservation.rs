use vstd::prelude::*;
use crate::spec::log::*;
use crate::spec::fifo_queue::*;
use crate::proof::invariants::*;
use crate::proof::log_steps::*;

verus! {

pub open spec fn well_formed_tick_segment(
  l: Log,
  tick_start: int,
  park_pos: int,
  tick_end_pos: int,
) -> bool {
  &&& 0 <= tick_start
  &&& tick_start < park_pos
  &&& park_pos < tick_end_pos
  &&& tick_end_pos < l.len()
  &&& is_tick_begin_at(l, tick_start)
  &&& is_park_at(l, park_pos)
  &&& is_tick_end_at(l, tick_end_pos)
  &&& tick_end_pos == l.len() - 1
  &&& (forall |k: int| tick_start < k < tick_end_pos ==>
    !is_tick_begin_at(l, k) && !is_tick_end_at(l, k))
  &&& (forall |k: int| tick_start <= k <= tick_end_pos && k != park_pos ==>
    !is_park_at(l, k))
}

pub open spec fn old_log_compatible(old_log: Log, new_log: Log, tick_start: int) -> bool {
  &&& tick_start == old_log.len()
  &&& old_log.len() < new_log.len()
  &&& old_log =~= new_log.subrange(0, old_log.len() as int)
}

// E5 preservation
proof fn tick_has_park_preserved(
  old_log: Log, new_log: Log,
  tick_start: int,
  park_pos: int, tick_end_pos: int,
)
  requires
    inv_tick_has_park(old_log),
    old_log_compatible(old_log, new_log, tick_start),
    well_formed_tick_segment(new_log, tick_start, park_pos, tick_end_pos),
  ensures inv_tick_has_park(new_log),
{
  assert forall |i: int| is_tick_end_at(new_log, i) implies
    exists |p: int| #![auto] 0 <= p < i && is_park_at(new_log, p) &&
      no_tick_begin_between(new_log, p, i)
  by {
    if i < old_log.len() as int {
      assert(is_tick_end_at(old_log, i));
      let p = choose |p: int| 0 <= p < i && is_park_at(old_log, p) &&
        no_tick_begin_between(old_log, p, i);
      assert(is_park_at(new_log, p));
      assert forall |k: int| p < k <= i implies !is_tick_begin_at(new_log, k) by {
        assert(!is_tick_begin_at(old_log, k));
      }
    } else {
      assert(i == tick_end_pos);
      assert(is_park_at(new_log, park_pos));
      assert forall |k: int| park_pos < k <= tick_end_pos implies
        !is_tick_begin_at(new_log, k) by {
        if k < tick_end_pos { assert(!is_tick_begin_at(new_log, k)); }
      }
    }
  }
}

// E3 preservation: poll_within_tick
proof fn poll_within_tick_preserved(
  old_log: Log, new_log: Log,
  tick_start: int,
  park_pos: int, tick_end_pos: int,
)
  requires
    inv_poll_within_tick(old_log),
    old_log_compatible(old_log, new_log, tick_start),
    well_formed_tick_segment(new_log, tick_start, park_pos, tick_end_pos),
  ensures inv_poll_within_tick(new_log),
{
  assert forall |i: int| is_poll_task_at(new_log, i) implies
    exists |tb: int| #![auto]
      0 <= tb < i && is_tick_begin_at(new_log, tb) &&
      no_tick_begin_between(new_log, tb, i)
  by {
    if i < old_log.len() as int {
      assert(is_poll_task_at(old_log, i));
      let tb = choose |tb: int| 0 <= tb < i && is_tick_begin_at(old_log, tb) &&
        no_tick_begin_between(old_log, tb, i);
      assert(is_tick_begin_at(new_log, tb));
      assert forall |k: int| tb < k <= i implies !is_tick_begin_at(new_log, k) by {
        assert(!is_tick_begin_at(old_log, k));
      }
    } else {
      assert(tick_start < i);
      assert(is_tick_begin_at(new_log, tick_start));
      assert forall |k: int| tick_start < k <= i implies
        !is_tick_begin_at(new_log, k) by {
        assert(!is_tick_begin_at(new_log, k));
      }
    }
  }
}

// E2 preservation: tick_polls_if_runnable
proof fn tick_polls_if_runnable_preserved(
  old_log: Log, new_log: Log,
  tick_start: int,
  park_pos: int, tick_end_pos: int,
  new_tick_has_poll: bool,
)
  requires
    inv_tick_polls_if_runnable(old_log),
    old_log_compatible(old_log, new_log, tick_start),
    well_formed_tick_segment(new_log, tick_start, park_pos, tick_end_pos),
    // For the new tick: if fifo_queue_at(new_log, tick_start) is non-empty, there's a PollTask
    new_tick_has_poll || !has_live_entry(new_log, tick_start),
    new_tick_has_poll ==> exists |q: int| #![auto] tick_start < q < tick_end_pos &&
      is_poll_task_at(new_log, q),
  ensures inv_tick_polls_if_runnable(new_log),
{
  assert forall |i: int|
    is_tick_begin_at(new_log, i) && has_live_entry(new_log, i) implies
    exists |j: int| #![auto]
      j > i && is_poll_task_at(new_log, j) &&
      (forall |k: int| i < k < j ==> !#[trigger] is_tick_end_at(new_log, k))
  by {
    if i < old_log.len() as int {
      assert(is_tick_begin_at(old_log, i));
      crate::spec::fifo_queue::has_live_entry_prefix(old_log, new_log, i);
      assert(has_live_entry(old_log, i));
      let j = choose |j: int| j > i && is_poll_task_at(old_log, j) &&
        (forall |k: int| i < k < j ==> !is_tick_end_at(old_log, k));
      assert(j < old_log.len());
      assert(old_log[j] == new_log[j]);
      assert(is_poll_task_at(new_log, j));
      assert forall |k: int| i < k < j implies !is_tick_end_at(new_log, k) by {
        assert(new_log[k] == old_log[k]);
        assert(!is_tick_end_at(old_log, k));
      }
    } else {
      assert(i == tick_start);
      // This is the new tick
    }
  }
}

/// The rules about whole ticks survive one more tick.
pub proof fn executor_inv_after_tick(
  old_log: Log, new_log: Log, every: nat, per_tick: nat,
  tick_start: int, park_pos: int, tick_end_pos: int,
)
  requires
    executor_inv(old_log, every, per_tick),
    steps_ok(new_log, every),
    old_log_compatible(old_log, new_log, tick_start),
    well_formed_tick_segment(new_log, tick_start, park_pos, tick_end_pos),
    looks_in_vain_between(new_log, tick_start, tick_end_pos)
      || count_poll_tasks_in_range(new_log, tick_start, tick_end_pos) >= per_tick,
    has_live_entry(new_log, tick_start) ==>
      exists |q: int| tick_start < q < tick_end_pos && is_poll_task_at(new_log, q),
  ensures
    executor_inv(new_log, every, per_tick),
{
  eq_tick_has_park(old_log);
  eq_tick_polls_if_runnable(old_log);
  eq_poll_within_tick(old_log);
  tick_has_park_preserved(old_log, new_log, tick_start, park_pos, tick_end_pos);
  poll_within_tick_preserved(old_log, new_log, tick_start, park_pos, tick_end_pos);
  let has_poll = exists |q: int| tick_start < q < tick_end_pos && is_poll_task_at(new_log, q);
  tick_polls_if_runnable_preserved(
    old_log, new_log, tick_start, park_pos, tick_end_pos, has_poll);
  eq_tick_has_park(new_log);
  eq_tick_polls_if_runnable(new_log);
  eq_poll_within_tick(new_log);
  let p = tick_looks_at_global(per_tick);
  assert forall |i: int| #[trigger] (p.acceptance)(new_log, i) implies (p.validity)(new_log, i) by {
    assert(is_tick_end_at(new_log, i));
    if i < old_log.len() {
      assert(old_log[i] == new_log[i]);
      assert((p.acceptance)(old_log, i));
      last_tick_begin_prefix(old_log, new_log, i);
      last_tick_begin_bounds(old_log, i);
      let begin = find_last_tick_begin(old_log, i);
      if looks_in_vain_between(old_log, begin, i) {
        let q = choose |q: int| begin <= q < i && #[trigger] is_take_global_at(old_log, q)
          && fifo_queue_at(old_log, q + 1).len() == 0;
        fifo_queue_prefix_preserved(old_log, new_log, q + 1);
        assert(is_take_global_at(new_log, q));
      } else if begin >= 0 {
        count_polls(old_log, begin, i);
        count_polls(new_log, begin, i);
        assert(old_log.take(i) =~= new_log.take(i));
        assert(old_log.take(begin) =~= new_log.take(begin));
      }
    } else {
      assert(i == tick_end_pos);
      last_tick_begin_is(new_log, tick_start, tick_end_pos);
    }
  }
  steps_follow_rules(new_log, every);
}

proof fn last_tick_begin_prefix(old_log: Log, new_log: Log, i: int)
  requires
    -1 <= i < old_log.len() <= new_log.len(),
    old_log =~= new_log.subrange(0, old_log.len() as int),
  ensures
    find_last_tick_begin(old_log, i) == find_last_tick_begin(new_log, i),
  decreases i + 1,
{
  if i >= 0 {
    assert(old_log[i] == new_log[i]);
    last_tick_begin_prefix(old_log, new_log, i - 1);
  }
}

proof fn last_tick_begin_bounds(l: Log, i: int)
  requires -1 <= i,
  ensures -1 <= find_last_tick_begin(l, i) <= i,
  decreases i + 1,
{
  if i >= 0 { last_tick_begin_bounds(l, i - 1); }
}

proof fn last_tick_begin_is(l: Log, begin: int, i: int)
  requires
    0 <= begin <= i < l.len(),
    is_tick_begin_at(l, begin),
    forall |k: int| begin < k <= i ==> !is_tick_begin_at(l, k),
  ensures
    find_last_tick_begin(l, i) == begin,
  decreases i,
{
  if i > begin {
    assert(!is_tick_begin_at(l, i));
    last_tick_begin_is(l, begin, i - 1);
  }
}

}
