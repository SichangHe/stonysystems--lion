use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use crate::executor::{executor_module_spec, executor_progress};
#[cfg(verus_keep_ghost)]
use crate::executor::invariants::{executor_inv, Numbers};
#[cfg(verus_keep_ghost)]
use crate::executor::invariants::fifo_task_selection::*;
#[cfg(verus_keep_ghost)]
use crate::executor::invariants::looks_at_global_queue::*;
#[cfg(verus_keep_ghost)]
use crate::executor::invariants::valid_task_polling::*;
#[cfg(verus_keep_ghost)]
use crate::executor::proof::local_wait::*;
#[cfg(verus_keep_ghost)]
use crate::executor::proof::progress::*;
#[allow(unused_imports)]
use crate::executor::spec::events::*;
#[allow(unused_imports)]
use crate::executor::spec::global_log::*;
use crate::executor::spec::log::*;
use crate::executor::spec::types::*;
#[cfg(verus_keep_ghost)]
use crate::framework::module_spec::*;

// The wait in the global queue: an entry with k others before it is out within `global_wait`
// ticks, and then its task is in the local queue.

verus! {

/// So many ticks have at least one look at the global queue: a tick without one has `per_tick`
/// polls, and there are fewer than `every` polls in a row without a look first.
pub open spec fn ticks_per_look(c: Numbers) -> nat {
  if c.per_tick >= 1 { c.every / c.per_tick + 1 } else { 0 }
}

pub open spec fn global_wait(c: Numbers, k: nat) -> nat {
  (k + 1) * ticks_per_look(c)
}

/// The looks of a longer log begin with those of its prefix, and each later one is an event
/// after the prefix.
pub proof fn looks_extend(a: Log, b: Log)
  requires
    is_prefix_of(a, b),
  ensures
    looks_in_log(a).len() <= looks_in_log(b).len(),
    looks_in_log(a) =~= looks_in_log(b).take(looks_in_log(a).len() as int),
    (exists |i: int| a.len() <= i < b.len() && #[trigger] is_take_global_at(b, i))
      ==> looks_in_log(a).len() < looks_in_log(b).len(),
  decreases b.len(),
{
  if a.len() == b.len() {
    assert(a =~= b);
  } else {
    let b0 = b.drop_last();
    assert(a =~= b0.subrange(0, a.len() as int));
    looks_extend(a, b0);
    if exists |i: int| a.len() <= i < b.len() && #[trigger] is_take_global_at(b, i) {
      let i = choose |i: int| a.len() <= i < b.len() && #[trigger] is_take_global_at(b, i);
      if i < b0.len() { assert(is_take_global_at(b0, i)); }
    }
  }
}

/// The event behind look number n.
pub proof fn look_event(a: Log, b: Log, n: int) -> (i: int)
  requires
    is_prefix_of(a, b),
    looks_in_log(a).len() <= n < looks_in_log(b).len(),
  ensures
    a.len() <= i < b.len(),
    is_take_global_at(b, i),
    get_global_entry(b[i]) == looks_in_log(b)[n],
  decreases b.len(),
{
  if a.len() == b.len() {
    assert(a =~= b);
    0
  } else {
    let b0 = b.drop_last();
    assert(a =~= b0.subrange(0, a.len() as int));
    if n < looks_in_log(b0).len() { look_event(a, b0, n) } else { b.len() - 1 }
  }
}

/// A step looks at the global queue, or has all its polls.
proof fn step_looks_or_polls(l: Log, l2: Log, c: Numbers)
  requires
    executor_progress(l, l2, c),
  ensures
    looks_in_log(l2).len() > looks_in_log(l).len()
      || count_poll_tasks_in_range(l2, l.len() as int, l2.len() as int) >= c.per_tick,
{
  let end = l2.len() - 1;
  let rule = tick_looks_at_global(c.per_tick);
  assert(is_tick_end_at(l2, end));
  assert((rule.acceptance)(l2, end));
  assert((rule.validity)(l2, end));
  tick_begins_with_step(l, l2, c, end);
  if looks_in_vain_between(l2, l.len() as int, end) {
    looks_extend(l, l2);
  } else {
    polls_split(l2, l.len() as int, end, end + 1);
  }
}

proof fn steps_look_or_poll(l: Log, l2: Log, n: nat, c: Numbers)
  requires
    executor_inv(l, c),
    progress_n(executor_module_spec(c).progress, l, l2, n),
  ensures
    looks_in_log(l2).len() > looks_in_log(l).len()
      || count_poll_tasks_in_range(l2, l.len() as int, l2.len() as int) >= n * c.per_tick,
  decreases n,
{
  if n == 0 {
    assert(0 * c.per_tick == 0) by (nonlinear_arith);
  } else {
    let mid = progress_n_decompose(l, l2, n, c);
    let rest = (n - 1) as nat;
    progress_n_implies_prefix(mid, l2, rest, c);
    step_looks_or_polls(l, mid, c);
    steps_look_or_poll(mid, l2, rest, c);
    looks_extend(l, mid);
    looks_extend(mid, l2);
    polls_prefix_eq(mid, l2, l.len() as int, mid.len() as int);
    polls_split(l2, l.len() as int, mid.len() as int, l2.len() as int);
    assert(n * c.per_tick == rest * c.per_tick + c.per_tick) by (nonlinear_arith)
      requires n == rest + 1;
  }
}

/// `ticks_per_look` steps have a look.
proof fn steps_have_a_look(l: Log, l2: Log, c: Numbers)
  requires
    executor_inv(l, c),
    c.per_tick >= 1,
    progress_n(executor_module_spec(c).progress, l, l2, ticks_per_look(c)),
  ensures
    looks_in_log(l2).len() > looks_in_log(l).len(),
{
  let n = ticks_per_look(c);
  steps_look_or_poll(l, l2, n, c);
  progress_n_implies_prefix(l, l2, n, c);
  progress_n_preserves_inv(l, l2, n, c);
  looks_extend(l, l2);
  if looks_in_log(l2).len() <= looks_in_log(l).len() {
    let (every, per_tick) = (c.every, c.per_tick);
    assert(n * per_tick > every) by (nonlinear_arith)
      requires n == every / per_tick + 1, per_tick >= 1;
    let start = l.len() as int;
    let i = last_poll_in_range(l2, start, l2.len() as int);
    let rule = looks_first_often(c.every);
    assert((rule.acceptance)(l2, i));
    assert((rule.validity)(l2, i));
    if looks_first_between(l2, start, i) {
      let p = choose |p: int| start <= p < i && #[trigger] is_look_first_at(l2, p);
      assert(is_take_global_at(l2, p));
    }
  }
}

/// So j times as many have j looks.
proof fn steps_have_looks(l: Log, l2: Log, j: nat, c: Numbers)
  requires
    executor_inv(l, c),
    c.per_tick >= 1,
    progress_n(executor_module_spec(c).progress, l, l2, j * ticks_per_look(c)),
  ensures
    looks_in_log(l2).len() >= looks_in_log(l).len() + j,
  decreases j,
{
  let n = ticks_per_look(c);
  progress_n_implies_prefix(l, l2, j * n, c);
  looks_extend(l, l2);
  if j > 0 {
    let rest = (j - 1) as nat;
    assert(j * n == n + rest * n) by (nonlinear_arith) requires j == rest + 1;
    let mid = progress_n_split(l, l2, n, rest * n, c);
    steps_have_a_look(l, mid, c);
    progress_n_preserves_inv(l, mid, n, c);
    steps_have_looks(mid, l2, rest, c);
  }
}

/// Within `global_wait` steps the worker takes the entry with k others before it.
pub proof fn entry_is_taken(l: Log, l2: Log, g: GlobalLog, g2: GlobalLog, k: nat, n: nat, c: Numbers) -> (i: int)
  requires
    executor_inv(l, c),
    c.per_tick >= 1,
    n >= global_wait(c, k),
    progress_n(executor_module_spec(c).progress, l, l2, n),
    logs_agree(l, g),
    logs_agree(l2, g2),
    g.is_prefix_of(g2),
    first_in_first_out(g2),
    k < global_queue(g).len(),
  ensures
    l.len() <= i < l2.len(),
    is_take_global_at(l2, i),
    get_global_entry(l2[i]) == Some(global_queue(g)[k as int]),
{
  let w = global_wait(c, k);
  let more = (n - w) as nat;
  let mid = progress_n_split(l, l2, w, more, c);
  steps_have_looks(l, mid, k + 1, c);
  progress_n_implies_prefix(mid, l2, more, c);
  progress_n_implies_prefix(l, l2, n, c);
  looks_extend(mid, l2);
  taken_after_its_place_in_line(l, l2, g, g2, k);
  look_event(l, l2, looks_in_log(l).len() as int + k)
}

// === Yields ===

/// No more yields are taken out than there were.
pub proof fn yields_waiting_not_negative(l: Log, tid: TID, c: Numbers, n: int)
  requires
    executor_inv(l, c),
    0 <= n <= l.len(),
  ensures
    yields_waiting(l.take(n), tid) >= 0,
  decreases n,
{
  if n > 0 {
    yields_waiting_not_negative(l, tid, c, n - 1);
    let i = n - 1;
    assert(l.take(n).drop_last() =~= l.take(i));
    if takes_yield(l[i], tid) {
      let rule = takes_only_waiting_yields();
      assert((rule.acceptance)(l, i));
      assert((rule.validity)(l, i));
    }
  }
}

pub proof fn global_wait_monotone(c: Numbers, k: nat, k2: nat)
  requires
    k <= k2,
  ensures
    global_wait(c, k) <= global_wait(c, k2),
{
  let t = ticks_per_look(c);
  assert((k + 1) * t <= (k2 + 1) * t) by (nonlinear_arith) requires k <= k2;
}

/// The first of the two waits: within `global_wait` steps, tid is polled or gets from the global
/// queue into the local one.
pub proof fn entry_reaches_local_queue(l: Log, l2: Log, g: GlobalLog, g2: GlobalLog, k: nat, n: nat, c: Numbers)
  requires
    executor_inv(l, c),
    c.per_tick >= 1,
    n >= global_wait(c, k),
    progress_n(executor_module_spec(c).progress, l, l2, n),
    logs_agree(l, g),
    logs_agree(l2, g2),
    g.is_prefix_of(g2),
    first_in_first_out(g2),
    k < global_queue(g).len(),
    !tid_returned_ready_before(l, l.len() as int, global_queue(g)[k as int].id),
  ensures
    ({
      let entry = global_queue(g)[k as int];
      ||| has_poll_task_for_id_after(l2, entry.id, l.len() as int)
      ||| tid_in_fifo_queue_at(l2, l2.len() as int, entry.id)
        && !tid_returned_ready_before(l2, l2.len() as int, entry.id)
    }),
{
  let entry = global_queue(g)[k as int];
  let tid = entry.id;
  let (a, b) = (l.len() as int, l2.len() as int);
  if !has_poll_task_for_id_after(l2, tid, a) {
    let i = entry_is_taken(l, l2, g, g2, k, n, c);
    progress_n_implies_prefix(l, l2, n, c);
    progress_n_preserves_inv(l, l2, n, c);
    returned_ready_prefix(l, l2, a, tid);
    assert forall |j: int| a <= j < b implies !#[trigger] is_poll_task_for_id_at(l2, j, tid) by {
      assert(l2[j] == l2[j]);
    }
    not_finished_extends(l2, tid, a, i + 1);
    assert(ids(get_joined(l2[i]))[0] == tid);
    joining_adds_tid_to_queue(l2, tid, i);
    tid_survives_or_polled_in_range(l2, tid, i + 1, b, c);
  }
}

}
