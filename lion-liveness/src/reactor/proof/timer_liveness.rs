use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use crate::reactor::spec::log::*;
#[cfg(verus_keep_ghost)]
use crate::reactor::spec::events::*;
#[cfg(verus_keep_ghost)]
use crate::reactor::spec::types::*;
#[cfg(verus_keep_ghost)]
use crate::reactor::invariants::reactor_inv;
#[cfg(verus_keep_ghost)]
use super::round_extension::*;
#[cfg(verus_keep_ghost)]
use super::timer_predicates::*;
#[cfg(verus_keep_ghost)]
use crate::reactor::invariants::wake_on_expired::timer_not_deregistered_through;

verus! {

/// ASSUMED of the clock: after n looks at it since the timer was registered at reg, it has shown the deadline. Each round
/// of the reactor looks once. Nothing says that the clock moves on between two looks, and a busy worker does
/// many rounds in one millisecond.
pub open spec fn deadline_comes_within(l: Log, reg: int, n: nat) -> bool {
  count_get_current_time_in_range(l, reg, l.len() as int) >= n
    ==> get_register_timer_deadline(l[reg]) <= max_timestamp_up_to(l, l.len() as int)
}

/// A timer that is not taken away has woken its own waker after n looks at the clock.
pub proof fn timer_wakes(l: Log, reg: int, n: nat)
  requires
    reactor_inv(l),
    0 <= reg < l.len(),
    is_succ_register_timer_at(l, reg),
    timer_not_deregistered_through(l, reg, l.len() as int),
    deadline_comes_within(l, reg, n),
    count_get_current_time_in_range(l, reg, l.len() as int) >= n,
  ensures
    crate::reactor::spec::log::has_wake_task_for_timer_after(l, reg, reg + 1),
    crate::reactor::contracts::bounded_timer_wakeup::response_at(l, reg),
{
  let rid = get_register_timer_rid(l[reg]);
  let k0 = super::timeout_triggers_wake::first_wake_rid_from(l, rid, reg + 1);
  super::timeout_triggers_wake::first_wake_rid_props(l, rid, reg + 1);
  // active up to k0: not deregistered (env) + no rid-wake before k0 (k0 is first)
  assert(crate::reactor::spec::log::timer_active_at(l, reg, k0)) by {
    assert forall |m: int| reg < m < k0 implies
      !crate::reactor::spec::log::timer_retired_at(l, rid, m) by {
      if crate::reactor::spec::log::timer_retired_at(l, rid, m) {
        crate::reactor::spec::log::reveal_timer_retired_implies(l, rid, m);
      }
    }
  }
  if k0 < l.len() {
    // a wake already fired in the current window; it is ours (waker matches)
    super::timeout_triggers_wake::active_rid_wake_is_ours(l, reg, k0);
    assert(crate::reactor::spec::log::has_wake_task_for_timer_after(l, reg, reg + 1)) by {
      assert(reg + 1 <= k0 < l.len() &&
        crate::reactor::spec::log::is_wake_task_at(l, k0) &&
        get_wake_task_source_rid(l[k0]) == rid &&
        get_wake_task_waker(l[k0]) == get_register_timer_waker(l[reg]));
    }
  } else {
    // no rid-wake yet ⟹ timer active to len (not deregistered + no wake)
    assert(timer_remains_active_between(l, reg, reg + 1, l.len() as int)) by {
      assert forall |i: int| reg + 1 <= i < l.len() implies
        crate::reactor::spec::log::timer_active_at(l, reg, i) by {
        assert forall |m: int| reg < m < i implies
          !crate::reactor::spec::log::timer_retired_at(l, rid, m) by {
          if crate::reactor::spec::log::timer_retired_at(l, rid, m) {
            crate::reactor::spec::log::reveal_timer_retired_implies(l, rid, m);
          }
        }
      }
    }
    let deadline = get_register_timer_deadline(l[reg]);
    timeout_gives_wake(l, reg, deadline);
  }
  assert(crate::reactor::contracts::bounded_timer_wakeup::response_at(l, reg)) by {
    let w: int = choose |w: int|
      reg + 1 <= w < l.len() &&
      crate::reactor::spec::log::is_wake_task_at(l, w) &&
      get_wake_task_source_rid(l[w]) == rid &&
      get_wake_task_waker(l[w]) == get_register_timer_waker(l[reg]);
  }
}

// Searches for the first crossing of `deadline` between `start` and `end`.
// Returns an index where a GetCurrentTime with ts >= deadline appears, and
// no earlier GetCurrentTime in [start, idx) has ts >= deadline.
//
// Existence is guaranteed by the precondition that `max_ts` grew past
// `deadline` in this range.
#[verifier::rlimit(50)]
proof fn find_first_crossing(l: Log, start: int, end: int, deadline: InstantView)
    -> (idx: int)
  requires
    0 <= start <= end <= l.len(),
    max_timestamp_up_to(l, start) < deadline,
    max_timestamp_up_to(l, end) >= deadline,
  ensures
    start <= idx < end,
    is_get_current_time_at(l, idx),
    get_current_timestamp(l[idx]) >= deadline,
    forall |j: int| start <= j < idx && is_get_current_time_at(l, j) ==>
      get_current_timestamp(#[trigger] l[j]) < deadline,
  decreases end - start
{
  if start == end {
    // Contradicts max_ts(start) < deadline <= max_ts(end) when start == end.
    assert(false);
    return 0;
  }
  // Inspect the (end - 1)-th event vs (end-1)-th max_timestamp.
  // Easier: scan forward.
  if is_get_current_time_at(l, start) && get_current_timestamp(l[start]) >= deadline {
    return start;
  }
  // The event at `start` is either non-GetCurrentTime, or has ts < deadline.
  // In either case, max_ts(l, start + 1) <= max(max_ts(l, start), ts_at_start)
  // and if ts_at_start < deadline, still < deadline.
  let max_at_start_plus_1 = max_timestamp_up_to(l, start + 1);
  assert(max_at_start_plus_1 < deadline) by {
    if is_get_current_time_at(l, start) {
      // ts_at_start < deadline (by the else branch above)
      assert(get_current_timestamp(l[start]) < deadline);
    } else {
      // max_ts unchanged
    }
  };
  let idx = find_first_crossing(l, start + 1, end, deadline);
  // Forall holds: for j == start, GetCurrentTime ⇒ ts < deadline. For j > start, recursion.
  assert forall |j: int| start <= j < idx && is_get_current_time_at(l, j) implies
    get_current_timestamp(#[trigger] l[j]) < deadline
  by {
    if j == start {
      assert(get_current_timestamp(l[start]) < deadline);
    }
  };
  idx
}

proof fn no_ts_in_range_same_max(l: Log, start: int, end: int)
  requires
    0 <= start <= end <= l.len(),
    forall |j: int| start <= j < end ==> !is_get_current_time_at(l, j),
  ensures
    max_timestamp_up_to(l, start) == max_timestamp_up_to(l, end),
  decreases end - start
{
  if start == end {
    // trivial
  } else {
    no_ts_in_range_same_max(l, start, end - 1);
    assert(!is_get_current_time_at(l, end - 1));
  }
}

// The timer is still active, and the clock has reached its deadline. So the first look at the clock that shows this
// is the timeout, and `timeout_triggers_wake_lemma` gives the wake.
#[verifier::rlimit(50)]
proof fn timeout_gives_wake(
  l: Log,
  register_idx: int,
  deadline: InstantView,
)
  requires
    reactor_inv(l),
    0 <= register_idx < l.len(),
    is_succ_register_timer_at(l, register_idx),
    get_register_timer_deadline(l[register_idx]) == deadline,
    timer_remains_active_between(l, register_idx, register_idx + 1, l.len() as int),
    timer_not_deregistered_through(l, register_idx, l.len() as int),
    deadline <= max_timestamp_up_to(l, l.len() as int),
  ensures
    has_wake_task_for_timer_after(l, register_idx, register_idx + 1),
{
  use crate::reactor::invariants::{reactor_action_safety_inv, timer_deadline_future};
  use crate::framework::action_safety::action_safety_satisfied;

  // 1. timer_deadline_future: deadline > max_ts(l, register_idx)
  assert(reactor_action_safety_inv(l));
  assert(action_safety_satisfied(timer_deadline_future::timer_deadline_future(), l));
  let tdf = timer_deadline_future::timer_deadline_future();
  assert((tdf.acceptance)(l, register_idx));
  assert((tdf.validity)(l, register_idx));
  assert(deadline > max_timestamp_up_to(l, register_idx));

  // 2. register_idx is RegisterTimer not GetCurrentTime
  assert(!is_get_current_time_at(l, register_idx));
  no_ts_in_range_same_max(l, register_idx, register_idx + 1);
  assert(max_timestamp_up_to(l, register_idx + 1) == max_timestamp_up_to(l, register_idx));
  assert(max_timestamp_up_to(l, register_idx + 1) < deadline);

  // 3. Find the first crossing in (register_idx, l.len())
  let timeout_idx = find_first_crossing(l, register_idx + 1, l.len() as int, deadline);
  assert(register_idx + 1 <= timeout_idx < l.len());
  assert(is_get_current_time_at(l, timeout_idx));
  assert(get_current_timestamp(l[timeout_idx]) >= deadline);

  // 4. Verify is_first_timeout_point(l, register_idx, timeout_idx)
  assert(is_first_timeout_point(l, register_idx, timeout_idx)) by {
    assert forall |j: int|
      register_idx < j < timeout_idx && is_get_current_time_at(l, j) implies
      get_current_timestamp(#[trigger] l[j]) < deadline
    by {
      if j == register_idx {
        // register_idx is not a GetCurrentTime
        assert(false);
      } else {
        // register_idx + 1 <= j < timeout_idx
        assert(register_idx + 1 <= j < timeout_idx);
      }
    };
  };

  // 5. The timer is active at the timeout
  assert(timer_active_at(l, register_idx, timeout_idx));

  // is_timeout_point requires timer_active_at, GetCurrentTime, ts >= deadline,
  // and is_first_timeout_point — all established.
  assert(is_timeout_point(l, register_idx, timeout_idx));

  // For timeout_triggers_wake_lemma, also need:
  //   timer_remains_active_between(l, register_idx, timeout_idx, l.len() as int)
  assert(timer_remains_active_between(l, register_idx, timeout_idx, l.len() as int)) by {
    assert forall |i: int| timeout_idx <= i < l.len() implies
      timer_active_at(l, register_idx, i)
    by { };
  };

  // 6. Apply timeout_triggers_wake_lemma
  super::timeout_triggers_wake::timeout_triggers_wake_lemma(l, register_idx, timeout_idx);
  assert(has_wake_task_for_timer_after(l, register_idx, register_idx + 1));
}

}
