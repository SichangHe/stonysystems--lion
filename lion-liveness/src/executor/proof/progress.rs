use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use crate::executor::{executor_module_spec, executor_progress, is_complete_tick_cycle};
#[cfg(verus_keep_ghost)]
use crate::executor::invariants::executor_inv;
use crate::executor::spec::log::*;
#[cfg(verus_keep_ghost)]
use crate::framework::module_spec::*;

// Lemmas on runs of n steps, and on what one step adds to the log.

verus! {

pub proof fn progress_preserves_executor_inv(per_tick: nat)
  ensures
    progress_preserves_wf(executor_module_spec(per_tick)),
{
}

/// The first of n steps, and the rest.
pub proof fn progress_n_decompose(l: Log, l_prime: Log, n: nat, per_tick: nat) -> (l_mid: Log)
  requires
    n >= 1,
    progress_n(executor_module_spec(per_tick).progress, l, l_prime, n),
  ensures
    executor_progress(l, l_mid, per_tick),
    progress_n(executor_module_spec(per_tick).progress, l_mid, l_prime, (n - 1) as nat),
{
  let progress = executor_module_spec(per_tick).progress;
  let trace: Seq<Log> = choose |trace: Seq<Log>|
    #![trigger trace.len()]
    trace.len() == n + 1 && trace.first() == l && trace.last() == l_prime
    && is_valid_trace(progress, trace);
  let rest = trace.subrange(1, trace.len() as int);
  assert(progress(trace[0], trace[1]));
  assert(is_valid_trace(progress, rest)) by {
    assert forall |i: int| 0 <= i < rest.len() - 1 implies progress(#[trigger] rest[i], rest[i + 1]) by {
      assert(progress(trace[i + 1], trace[i + 2]));
    }
  }
  assert(rest.len() == (n - 1) as nat + 1 && rest.first() == trace[1] && rest.last() == l_prime);
  trace[1]
}

/// n1 + n2 steps are n1 steps and then n2.
pub proof fn progress_n_split(l: Log, l_prime: Log, n1: nat, n2: nat, per_tick: nat) -> (l_mid: Log)
  requires
    progress_n(executor_module_spec(per_tick).progress, l, l_prime, n1 + n2),
  ensures
    progress_n(executor_module_spec(per_tick).progress, l, l_mid, n1),
    progress_n(executor_module_spec(per_tick).progress, l_mid, l_prime, n2),
{
  let progress = executor_module_spec(per_tick).progress;
  let trace: Seq<Log> = choose |trace: Seq<Log>|
    #![trigger trace.len()]
    trace.len() == n1 + n2 + 1 && trace.first() == l && trace.last() == l_prime
    && is_valid_trace(progress, trace);
  let a = trace.subrange(0, n1 as int + 1);
  let b = trace.subrange(n1 as int, trace.len() as int);
  assert(is_valid_trace(progress, a)) by {
    assert forall |i: int| 0 <= i < a.len() - 1 implies progress(#[trigger] a[i], a[i + 1]) by {
      assert(progress(trace[i], trace[i + 1]));
    }
  }
  assert(is_valid_trace(progress, b)) by {
    assert forall |i: int| 0 <= i < b.len() - 1 implies progress(#[trigger] b[i], b[i + 1]) by {
      assert(progress(trace[n1 + i], trace[n1 + i + 1]));
    }
  }
  assert(a.len() == n1 + 1 && a.first() == l && a.last() == trace[n1 as int]);
  assert(b.len() == n2 + 1 && b.first() == trace[n1 as int] && b.last() == l_prime);
  trace[n1 as int]
}

pub proof fn progress_n_zero(l: Log, l_prime: Log, per_tick: nat)
  requires
    progress_n(executor_module_spec(per_tick).progress, l, l_prime, 0),
  ensures
    l == l_prime,
{
}

pub proof fn progress_n_implies_prefix(l: Log, l_prime: Log, n: nat, per_tick: nat)
  requires
    progress_n(executor_module_spec(per_tick).progress, l, l_prime, n),
  ensures
    is_prefix_of(l, l_prime),
    l.len() + n <= l_prime.len(),
  decreases n,
{
  if n == 0 {
    progress_n_zero(l, l_prime, per_tick);
  } else {
    let l_mid = progress_n_decompose(l, l_prime, n, per_tick);
    progress_n_implies_prefix(l_mid, l_prime, (n - 1) as nat, per_tick);
    assert forall |i: int| 0 <= i < l.len() implies l[i] == l_prime[i] by {
      assert(l[i] == l_mid[i]);
      assert(l_mid[i] == l_prime[i]);
    }
  }
}

pub proof fn progress_n_preserves_inv(l: Log, l_prime: Log, n: nat, per_tick: nat)
  requires
    executor_inv(l, per_tick),
    progress_n(executor_module_spec(per_tick).progress, l, l_prime, n),
  ensures
    executor_inv(l_prime, per_tick),
  decreases n,
{
  if n == 0 {
    progress_n_zero(l, l_prime, per_tick);
  } else {
    let l_mid = progress_n_decompose(l, l_prime, n, per_tick);
    progress_n_preserves_inv(l_mid, l_prime, (n - 1) as nat, per_tick);
  }
}

// === Counting polls ===

pub proof fn polls_prefix_eq(a: Log, b: Log, start: int, end: int)
  requires
    is_prefix_of(a, b),
    0 <= start <= end <= a.len(),
  ensures
    count_poll_tasks_in_range(a, start, end) == count_poll_tasks_in_range(b, start, end),
  decreases end - start,
{
  if start < end {
    assert(a[start] == b[start]);
    polls_prefix_eq(a, b, start + 1, end);
  }
}

pub proof fn polls_split(l: Log, start: int, mid: int, end: int)
  requires
    0 <= start <= mid <= end <= l.len(),
  ensures
    count_poll_tasks_in_range(l, start, end)
      == count_poll_tasks_in_range(l, start, mid) + count_poll_tasks_in_range(l, mid, end),
  decreases mid - start,
{
  if start < mid {
    polls_split(l, start + 1, mid, end);
  }
}

/// A range with a poll has a last one.
pub proof fn last_poll_in_range(l: Log, start: int, end: int) -> (i: int)
  requires
    0 <= start <= end <= l.len(),
    count_poll_tasks_in_range(l, start, end) > 0,
  ensures
    start <= i < end,
    is_poll_task_at(l, i),
    count_poll_tasks_in_range(l, start, end) == count_poll_tasks_in_range(l, start, i) + 1,
  decreases end - start,
{
  polls_split(l, start, end - 1, end);
  assert(count_poll_tasks_in_range(l, end, end) == 0);
  if is_poll_task_at(l, end - 1) { end - 1 } else { last_poll_in_range(l, start, end - 1) }
}

pub proof fn polls_include(l: Log, start: int, end: int, i: int)
  requires
    0 <= start <= i < end <= l.len(),
    is_poll_task_at(l, i),
  ensures
    count_poll_tasks_in_range(l, start, end) >= 1,
{
  polls_split(l, start, i, end);
}

// === Counting tick ends ===

pub proof fn count_includes_tick_end_at(l: Log, start: int, end: int, d: int)
  requires
    0 <= start <= d < end <= l.len(),
    is_tick_end_at(l, d),
  ensures
    count_tick_ends_between(l, start, end) >= 1,
  decreases end - start,
{
  if start != d {
    count_includes_tick_end_at(l, start + 1, end, d);
  }
}

pub proof fn count_tick_ends_additivity_range(l: Log, start: int, mid: int, end: int)
  requires
    0 <= start <= mid <= end <= l.len(),
  ensures
    count_tick_ends_between(l, start, end)
      == count_tick_ends_between(l, start, mid) + count_tick_ends_between(l, mid, end),
  decreases mid - start,
{
  if start < mid {
    count_tick_ends_additivity_range(l, start + 1, mid, end);
  }
}

pub proof fn count_tick_ends_prefix_equals(a: Log, b: Log, start: int, end: int)
  requires
    is_prefix_of(a, b),
    0 <= start <= end <= a.len(),
  ensures
    count_tick_ends_between(a, start, end) == count_tick_ends_between(b, start, end),
  decreases end - start,
{
  if start < end {
    assert(a[start] == b[start]);
    count_tick_ends_prefix_equals(a, b, start + 1, end);
  }
}

pub proof fn single_progress_has_tick_end(l_prev: Log, l_next: Log, per_tick: nat)
  requires
    executor_progress(l_prev, l_next, per_tick),
  ensures
    count_tick_ends_between(l_next, l_prev.len() as int, l_next.len() as int) >= 1,
{
  assert(is_complete_tick_cycle(l_next, l_prev.len() as int, l_next.len() as int));
  count_includes_tick_end_at(l_next, l_prev.len() as int, l_next.len() as int, l_next.len() - 1);
}

/// The step's tick begins where the step does.
pub proof fn tick_begins_with_step(l_prev: Log, l_next: Log, per_tick: nat, i: int)
  requires
    executor_progress(l_prev, l_next, per_tick),
    l_prev.len() <= i < l_next.len(),
  ensures
    find_last_tick_begin(l_next, i) == l_prev.len(),
  decreases i,
{
  if i > l_prev.len() {
    assert(!is_tick_begin_at(l_next, i)) by {
      if i == l_next.len() - 1 { assert(is_tick_end_at(l_next, i)); }
    }
    tick_begins_with_step(l_prev, l_next, per_tick, i - 1);
  } else {
    assert(is_tick_begin_at(l_next, i));
  }
}

}
