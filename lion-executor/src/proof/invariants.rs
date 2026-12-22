use vstd::prelude::*;
use crate::spec::log::*;
use crate::spec::fifo_queue::*;
use crate::types::{TID, TaskView, PollResult};
use crate::framework::action_safety::*;
use crate::framework::local_liveness::*;

// ---------------------------------------------------------------------------
// Invariant templates (paper Listing 4): each executor property is an instance
// of ActionSafety<Log> or LocalLiveness<Log>, shared via lion-executor-spec.
// The template closures use the same predicates as the inlined inv_* below, so
// *_satisfied(P(), l) unfolds to the corresponding inv_*(l). The equivalence is
// made explicit in executor_inv_unfold below.
// ---------------------------------------------------------------------------

// action-safety instances (shared; ghost-gated — these are spec fns, absent
// from plain cargo builds)
#[cfg(verus_keep_ghost)]
pub use lion_executor_spec::invariants::fifo_task_selection::fifo_task_selection;
#[cfg(verus_keep_ghost)]
pub use lion_executor_spec::invariants::valid_task_polling::valid_task_polling;
#[cfg(verus_keep_ghost)]
pub use lion_executor_spec::invariants::poll_within_tick::poll_within_tick;
#[cfg(verus_keep_ghost)]
pub use lion_executor_spec::invariants::tick_has_park::tick_has_park;
#[cfg(verus_keep_ghost)]
pub use lion_executor_spec::invariants::tick_has_pop_injection::tick_has_pop_injection;
#[cfg(verus_keep_ghost)]
pub use lion_executor_spec::invariants::tick_has_drain_deferred::tick_has_drain_deferred;
#[cfg(verus_keep_ghost)]
pub use lion_executor_spec::invariants::tick_has_drain_task_wake::tick_has_drain_task_wake;

// local-liveness instances (shared)
#[cfg(verus_keep_ghost)]
pub use lion_executor_spec::invariants::park_drain_reactor_wake::park_drain_reactor_wake;
#[cfg(verus_keep_ghost)]
pub use lion_executor_spec::invariants::tick_polls_if_runnable::tick_polls_if_runnable;

// helper predicates shared with the templates
#[cfg(verus_keep_ghost)]
pub use lion_executor_spec::invariants::valid_task_polling::{
  tid_was_injected_before, tid_returned_ready_before, tid_is_invalid};

verus! {

// E1: After park, drain_reactor_wake occurs before tick_end (same tick)
pub open spec fn inv_park_drain_reactor_wake(l: Log) -> bool {
  forall |i: int| is_park_at(l, i) ==>
    exists |j: int| #![auto]
      j > i && is_drain_reactor_wake_at(l, j) &&
      no_tick_end_between(l, i, j)
}

// E2: TICK_POLLS_IF_RUNNABLE
// If the FIFO queue is non-empty at tick_begin, then a PollTask occurs before tick_end
pub open spec fn inv_tick_polls_if_runnable(l: Log) -> bool {
  forall |i: int|
    is_tick_begin_at(l, i) && has_live_entry(l, i) ==>
    exists |j: int| #![auto]
      j > i && is_poll_task_at(l, j) &&
      (forall |k: int| i < k < j ==> !#[trigger] is_tick_end_at(l, k))
}

// E3: Every PollTask has a preceding tick_begin (polls only happen within ticks)
pub open spec fn inv_poll_within_tick(l: Log) -> bool {
  forall |i: int| is_poll_task_at(l, i) ==>
    exists |tb: int| #![auto]
      0 <= tb < i && is_tick_begin_at(l, tb) &&
      no_tick_begin_between(l, tb, i)
}

// E4: VALID_TASK_POLLING (enhanced)
// Every polled task was previously injected, and
// result == Invalid <==> tid_is_invalid
pub open spec fn inv_valid_task_polling(l: Log) -> bool {
  forall |i: int| is_poll_task_at(l, i) ==> {
    let tid = get_poll_task_id(l[i]);
    let result = get_poll_result(l[i]);
    tid_was_injected_before(l, i, tid) &&
    (result == PollResult::<()>::Invalid <==> tid_is_invalid(l, i, tid))
  }
}

// E5: Every tick contains a park
pub open spec fn inv_tick_has_park(l: Log) -> bool {
  forall |i: int| is_tick_end_at(l, i) ==>
    exists |p: int| #![auto]
      0 <= p < i && is_park_at(l, p) &&
      no_tick_begin_between(l, p, i)
}

// E6: Every tick contains a pop_injection
pub open spec fn inv_tick_has_pop_injection(l: Log) -> bool {
  forall |i: int| is_tick_end_at(l, i) ==>
    exists |p: int| #![auto]
      0 <= p < i && is_pop_injection_at(l, p) &&
      no_tick_begin_between(l, p, i)
}

// E7: Every tick contains a drain_deferred
pub open spec fn inv_tick_has_drain_deferred(l: Log) -> bool {
  forall |i: int| is_tick_end_at(l, i) ==>
    exists |d: int| #![auto]
      0 <= d < i && is_drain_deferred_at(l, d) &&
      no_tick_begin_between(l, d, i)
}

// E8: Every tick contains a drain_task_wake
pub open spec fn inv_tick_has_drain_task_wake(l: Log) -> bool {
  forall |i: int| is_tick_end_at(l, i) ==>
    exists |d: int| #![auto]
      0 <= d < i && is_drain_task_wake_at(l, d) &&
      no_tick_begin_between(l, d, i)
}

// E9: FIFO_TASK_SELECTION
// Every PollTask uses up queue entries from the front: entries of finished tasks,
// then its own entry or a stale one (see poll_ok_at).
pub open spec fn inv_fifo_task_selection(l: Log) -> bool {
  forall |i: int| is_poll_task_at(l, i) ==> {
    poll_ok_at(l, i, get_poll_task_id(l[i]), get_poll_consumed(l[i]))
  }
}

// Combined structural invariant (E1, E5-E8)
pub open spec fn structural_inv(l: Log) -> bool {
  local_liveness_satisfied(park_drain_reactor_wake(), l) &&
  action_safety_satisfied(tick_has_park(), l) &&
  action_safety_satisfied(tick_has_pop_injection(), l) &&
  action_safety_satisfied(tick_has_drain_deferred(), l) &&
  action_safety_satisfied(tick_has_drain_task_wake(), l)
}

// Combined semantic invariant (E2-E4, E9)
pub open spec fn semantic_inv(l: Log) -> bool {
  local_liveness_satisfied(tick_polls_if_runnable(), l) &&
  action_safety_satisfied(poll_within_tick(), l) &&
  action_safety_satisfied(valid_task_polling(), l) &&
  action_safety_satisfied(fifo_task_selection(), l)
}

// Full executor invariant: all properties
pub open spec fn executor_inv(l: Log) -> bool {
  structural_inv(l) &&
  semantic_inv(l)
}

// Per-property equivalence helpers: each template instance is logically the
// same predicate as the matching inlined inv_*. We prove both directions
// pointwise: a single closure application (p.acceptance)(l, i) beta-reduces to
// the underlying predicate, which lets the two foralls line up index by index.

pub proof fn eq_park_drain_reactor_wake(l: Log)
  ensures local_liveness_satisfied(park_drain_reactor_wake(), l) <==> inv_park_drain_reactor_wake(l)
{
  let p = park_drain_reactor_wake();
  if local_liveness_satisfied(p, l) {
    assert forall |i: int| is_park_at(l, i) implies
      (exists |j: int| #![auto] j > i && is_drain_reactor_wake_at(l, j) && no_tick_end_between(l, i, j)) by {
      assert((p.acceptance)(l, i));
      let j = choose |j: int| #![trigger (p.fulfillment)(l, i, j)] j > i && (p.fulfillment)(l, i, j) && (p.timely)(l, i, j);
      assert((p.fulfillment)(l, i, j));
      assert((p.timely)(l, i, j));
    }
  }
  if inv_park_drain_reactor_wake(l) {
    assert forall |i: int| #[trigger] (p.acceptance)(l, i) implies
      (exists |j: int| #![trigger (p.fulfillment)(l, i, j)] j > i && (p.fulfillment)(l, i, j) && (p.timely)(l, i, j)) by {
      assert(is_park_at(l, i));
      let j = choose |j: int| #![auto] j > i && is_drain_reactor_wake_at(l, j) && no_tick_end_between(l, i, j);
      assert((p.fulfillment)(l, i, j));
      assert((p.timely)(l, i, j));
    }
  }
}

pub proof fn eq_tick_polls_if_runnable(l: Log)
  ensures local_liveness_satisfied(tick_polls_if_runnable(), l) <==> inv_tick_polls_if_runnable(l)
{
  let p = tick_polls_if_runnable();
  if local_liveness_satisfied(p, l) {
    assert forall |i: int| is_tick_begin_at(l, i) && has_live_entry(l, i) implies
      (exists |j: int| #![auto] j > i && is_poll_task_at(l, j) &&
        (forall |k: int| i < k < j ==> !#[trigger] is_tick_end_at(l, k))) by {
      assert((p.acceptance)(l, i));
      let j = choose |j: int| #![trigger (p.fulfillment)(l, i, j)] j > i && (p.fulfillment)(l, i, j) && (p.timely)(l, i, j);
      assert((p.fulfillment)(l, i, j));
      assert((p.timely)(l, i, j));
    }
  }
  if inv_tick_polls_if_runnable(l) {
    assert forall |i: int| #[trigger] (p.acceptance)(l, i) implies
      (exists |j: int| #![trigger (p.fulfillment)(l, i, j)] j > i && (p.fulfillment)(l, i, j) && (p.timely)(l, i, j)) by {
      assert(is_tick_begin_at(l, i) && has_live_entry(l, i));
      let j = choose |j: int| #![auto] j > i && is_poll_task_at(l, j) &&
        (forall |k: int| i < k < j ==> !#[trigger] is_tick_end_at(l, k));
      assert((p.fulfillment)(l, i, j));
      assert((p.timely)(l, i, j));
    }
  }
}

pub proof fn eq_tick_has_park(l: Log)
  ensures action_safety_satisfied(tick_has_park(), l) <==> inv_tick_has_park(l)
{
  let p = tick_has_park();
  if action_safety_satisfied(p, l) {
    assert forall |i: int| is_tick_end_at(l, i) implies
      (exists |q: int| #![auto] 0 <= q < i && is_park_at(l, q) && no_tick_begin_between(l, q, i)) by {
      assert((p.acceptance)(l, i));
      assert((p.validity)(l, i));
    }
  }
  if inv_tick_has_park(l) {
    assert forall |i: int| #[trigger] (p.acceptance)(l, i) implies (p.validity)(l, i) by {
      assert(is_tick_end_at(l, i));
      assert(exists |q: int| #![auto] 0 <= q < i && is_park_at(l, q) && no_tick_begin_between(l, q, i));
    }
  }
}

pub proof fn eq_tick_has_pop_injection(l: Log)
  ensures action_safety_satisfied(tick_has_pop_injection(), l) <==> inv_tick_has_pop_injection(l)
{
  let p = tick_has_pop_injection();
  if action_safety_satisfied(p, l) {
    assert forall |i: int| is_tick_end_at(l, i) implies
      (exists |q: int| #![auto] 0 <= q < i && is_pop_injection_at(l, q) && no_tick_begin_between(l, q, i)) by {
      assert((p.acceptance)(l, i));
      assert((p.validity)(l, i));
    }
  }
  if inv_tick_has_pop_injection(l) {
    assert forall |i: int| #[trigger] (p.acceptance)(l, i) implies (p.validity)(l, i) by {
      assert(is_tick_end_at(l, i));
      assert(exists |q: int| #![auto] 0 <= q < i && is_pop_injection_at(l, q) && no_tick_begin_between(l, q, i));
    }
  }
}

pub proof fn eq_tick_has_drain_deferred(l: Log)
  ensures action_safety_satisfied(tick_has_drain_deferred(), l) <==> inv_tick_has_drain_deferred(l)
{
  let p = tick_has_drain_deferred();
  if action_safety_satisfied(p, l) {
    assert forall |i: int| is_tick_end_at(l, i) implies
      (exists |d: int| #![auto] 0 <= d < i && is_drain_deferred_at(l, d) && no_tick_begin_between(l, d, i)) by {
      assert((p.acceptance)(l, i));
      assert((p.validity)(l, i));
    }
  }
  if inv_tick_has_drain_deferred(l) {
    assert forall |i: int| #[trigger] (p.acceptance)(l, i) implies (p.validity)(l, i) by {
      assert(is_tick_end_at(l, i));
      assert(exists |d: int| #![auto] 0 <= d < i && is_drain_deferred_at(l, d) && no_tick_begin_between(l, d, i));
    }
  }
}

pub proof fn eq_tick_has_drain_task_wake(l: Log)
  ensures action_safety_satisfied(tick_has_drain_task_wake(), l) <==> inv_tick_has_drain_task_wake(l)
{
  let p = tick_has_drain_task_wake();
  if action_safety_satisfied(p, l) {
    assert forall |i: int| is_tick_end_at(l, i) implies
      (exists |d: int| #![auto] 0 <= d < i && is_drain_task_wake_at(l, d) && no_tick_begin_between(l, d, i)) by {
      assert((p.acceptance)(l, i));
      assert((p.validity)(l, i));
    }
  }
  if inv_tick_has_drain_task_wake(l) {
    assert forall |i: int| #[trigger] (p.acceptance)(l, i) implies (p.validity)(l, i) by {
      assert(is_tick_end_at(l, i));
      assert(exists |d: int| #![auto] 0 <= d < i && is_drain_task_wake_at(l, d) && no_tick_begin_between(l, d, i));
    }
  }
}

pub proof fn eq_poll_within_tick(l: Log)
  ensures action_safety_satisfied(poll_within_tick(), l) <==> inv_poll_within_tick(l)
{
  let p = poll_within_tick();
  if action_safety_satisfied(p, l) {
    assert forall |i: int| is_poll_task_at(l, i) implies
      (exists |tb: int| #![auto] 0 <= tb < i && is_tick_begin_at(l, tb) && no_tick_begin_between(l, tb, i)) by {
      assert((p.acceptance)(l, i));
      assert((p.validity)(l, i));
    }
  }
  if inv_poll_within_tick(l) {
    assert forall |i: int| #[trigger] (p.acceptance)(l, i) implies (p.validity)(l, i) by {
      assert(is_poll_task_at(l, i));
      assert(exists |tb: int| #![auto] 0 <= tb < i && is_tick_begin_at(l, tb) && no_tick_begin_between(l, tb, i));
    }
  }
}

pub proof fn eq_valid_task_polling(l: Log)
  ensures action_safety_satisfied(valid_task_polling(), l) <==> inv_valid_task_polling(l)
{
  let p = valid_task_polling();
  if action_safety_satisfied(p, l) {
    assert forall |i: int| is_poll_task_at(l, i) implies {
      let tid = get_poll_task_id(l[i]);
      let result = get_poll_result(l[i]);
      tid_was_injected_before(l, i, tid) &&
      (result == PollResult::<()>::Invalid <==> tid_is_invalid(l, i, tid))
    } by {
      assert((p.acceptance)(l, i));
      assert((p.validity)(l, i));
    }
  }
  if inv_valid_task_polling(l) {
    assert forall |i: int| #[trigger] (p.acceptance)(l, i) implies (p.validity)(l, i) by {
      assert(is_poll_task_at(l, i));
    }
  }
}

pub proof fn eq_fifo_task_selection(l: Log)
  ensures action_safety_satisfied(fifo_task_selection(), l) <==> inv_fifo_task_selection(l)
{
  let p = fifo_task_selection();
  if action_safety_satisfied(p, l) {
    assert forall |i: int| is_poll_task_at(l, i) implies
      poll_ok_at(l, i, get_poll_task_id(l[i]), get_poll_consumed(l[i])) by {
      assert((p.acceptance)(l, i));
      assert((p.validity)(l, i));
    }
  }
  if inv_fifo_task_selection(l) {
    assert forall |i: int| #[trigger] (p.acceptance)(l, i) implies (p.validity)(l, i) by {
      assert(is_poll_task_at(l, i));
    }
  }
}

// Equivalence bridge: the template form of executor_inv unfolds, property by
// property, to the inlined inv_* conjunction. Consumers that reason in terms of
// inv_* (preservation, tick) cross between the two forms through this lemma.
pub proof fn executor_inv_unfold(l: Log)
  ensures
    executor_inv(l) <==> (
      inv_park_drain_reactor_wake(l) &&
      inv_tick_has_park(l) &&
      inv_tick_has_pop_injection(l) &&
      inv_tick_has_drain_deferred(l) &&
      inv_tick_has_drain_task_wake(l) &&
      inv_tick_polls_if_runnable(l) &&
      inv_poll_within_tick(l) &&
      inv_valid_task_polling(l) &&
      inv_fifo_task_selection(l)
    ),
{
  eq_park_drain_reactor_wake(l);
  eq_tick_has_park(l);
  eq_tick_has_pop_injection(l);
  eq_tick_has_drain_deferred(l);
  eq_tick_has_drain_task_wake(l);
  eq_tick_polls_if_runnable(l);
  eq_poll_within_tick(l);
  eq_valid_task_polling(l);
  eq_fifo_task_selection(l);
}

// (tid_was_injected_before / tid_returned_ready_before / tid_is_invalid moved
// to lion-executor-spec::invariants::valid_task_polling; re-exported above.)

// Data invariant: all task_ids in local_queue were previously injected
pub open spec fn all_queue_tids_injected(l: Log, queue: Seq<TID>) -> bool {
  forall |k: int| 0 <= k < queue.len() as int ==>
    tid_was_injected_before(l, l.len() as int, queue[k])
}

// Data invariant: slab contents match log state
// A task is in the slab iff it was injected and hasn't returned Ready yet
pub open spec fn slab_matches_log(slab: IMap<TID, TaskView>, l: Log) -> bool {
  forall |tid: TID|
    slab.contains_key(tid) <==>
      (tid_was_injected_before(l, l.len() as int, tid) &&
       !tid_returned_ready_before(l, l.len() as int, tid))
}

// ===== Ghost task IDs =====
// live_map: exec ID -> ghost ID, for live tasks only.
// inv_map:  ghost ID -> exec ID, its inverse.
// next_ghost: the next unused ghost ID.
// The log names tasks by ghost ID only; nothing is assumed about exec IDs.

// The slab as seen by the log: one entry per live ghost ID.
pub open spec fn gslab(inv_map: Map<nat, TID>) -> IMap<TID, TaskView> {
  IMap::new(|g: TID| inv_map.contains_key(g), |g: TID| TaskView { id: g })
}

// (1) every live ghost ID is below the counter, (2) live_map's keys are
// exactly the slab's keys, (3)-(4) inv_map is live_map's inverse (so distinct
// live exec IDs have distinct ghost IDs).
pub open spec fn ghost_ids_wf(
  live_map: Map<TID, nat>, inv_map: Map<nat, TID>, next_ghost: nat, slab: IMap<TID, TaskView>,
) -> bool {
  &&& forall |r: TID| live_map.contains_key(r) ==> #[trigger] live_map[r] < next_ghost
  &&& forall |r: TID| #[trigger] live_map.contains_key(r) <==> slab.contains_key(r)
  &&& forall |r: TID| #[trigger] live_map.contains_key(r) ==>
        inv_map.contains_key(live_map[r]) && inv_map[live_map[r]] == r
  &&& forall |g: nat| #[trigger] inv_map.contains_key(g) ==>
        live_map.contains_key(inv_map[g]) && live_map[inv_map[g]] == g
}

// Every ghost ID ever injected (named in a successful PopInjection) is below
// the counter. This makes the counter's value fresh against the whole log.
pub open spec fn log_ghosts_below(l: Log, next_ghost: nat) -> bool {
  forall |j: int| 0 <= j < l.len() && is_pop_injection_at(l, j) &&
    #[trigger] get_pop_injection_task(l[j]).is_some() ==>
      get_pop_injection_task(l[j]).unwrap().id < next_ghost
}

// The pair names a live task under its current ghost ID.
pub open spec fn pair_live(live_map: Map<TID, nat>, p: (nat, nat)) -> bool {
  live_map.contains_key(p.0) && live_map[p.0] == p.1
}

// The local queue holds exec IDs only. Ghost `ghost_queue` is the spec queue: a prefix
// of `n_skipped` entries already skipped (all finished tasks), then one entry per
// queued exec ID: the ghost ID it was enqueued under. An entry is stale when
// its ghost ID is no longer live; a live one still names the same exec ID.
pub open spec fn queue_ok(
  live_map: Map<TID, nat>, inv_map: Map<nat, TID>, next_ghost: nat,
  q: Seq<TID>, ghost_queue: Seq<nat>, n_skipped: nat,
) -> bool {
  &&& ghost_queue.len() == n_skipped + q.len()
  &&& forall |k: int| 0 <= k < ghost_queue.len() ==> #[trigger] ghost_queue[k] < next_ghost
  &&& forall |k: int| 0 <= k < n_skipped ==> !inv_map.contains_key(#[trigger] ghost_queue[k])
  &&& forall |k: int| 0 <= k < q.len() && #[trigger] inv_map.contains_key(ghost_queue[n_skipped + k]) ==>
        inv_map[ghost_queue[n_skipped + k]] == q[k]
}

// Enqueueing a freshly inserted task (exec ID r, ghost ID next_ghost) keeps
// queue_ok, even if r is still named by stale entries.
pub proof fn queue_ok_push_fresh(
  live_map: Map<TID, nat>, inv_map: Map<nat, TID>, next_ghost: nat, slab: IMap<TID, TaskView>,
  q: Seq<TID>, ghost_queue: Seq<nat>, n_skipped: nat, r: TID,
)
  requires
    ghost_ids_wf(live_map, inv_map, next_ghost, slab),
    queue_ok(live_map, inv_map, next_ghost, q, ghost_queue, n_skipped),
  ensures
    queue_ok(live_map.insert(r, next_ghost), inv_map.insert(next_ghost, r), next_ghost + 1,
      q.push(r), ghost_queue.push(next_ghost), n_skipped),
{
  let inv2 = inv_map.insert(next_ghost, r);
  let q2 = q.push(r);
  let ghost_queue2 = ghost_queue.push(next_ghost);
  assert(!inv_map.contains_key(next_ghost)) by {
    if inv_map.contains_key(next_ghost) { assert(live_map[inv_map[next_ghost]] < next_ghost); }
  }
  assert forall |k: int| 0 <= k < ghost_queue2.len() implies #[trigger] ghost_queue2[k] < next_ghost + 1 by {
    if k < ghost_queue.len() { assert(ghost_queue2[k] == ghost_queue[k]); }
  }
  assert forall |k: int| 0 <= k < n_skipped implies !inv2.contains_key(#[trigger] ghost_queue2[k]) by {
    assert(ghost_queue2[k] == ghost_queue[k]);
    assert(ghost_queue[k] < next_ghost);
  }
  assert forall |k: int| 0 <= k < q2.len() && #[trigger] inv2.contains_key(ghost_queue2[n_skipped + k]) implies
    inv2[ghost_queue2[n_skipped + k]] == q2[k]
  by {
    if k < q.len() {
      assert(ghost_queue2[n_skipped + k] == ghost_queue[n_skipped + k]);
      assert(ghost_queue[n_skipped + k] < next_ghost);
      assert(q2[k] == q[k]);
    }
  }
}

// A live pair's ghost ID is in the slab, hence was injected.
pub proof fn live_pair_injected(
  l: Log, live_map: Map<TID, nat>, inv_map: Map<nat, TID>, next_ghost: nat,
  slab: IMap<TID, TaskView>, p: (nat, nat),
)
  requires
    ghost_ids_wf(live_map, inv_map, next_ghost, slab),
    slab_matches_log(gslab(inv_map), l),
    pair_live(live_map, p),
  ensures
    tid_was_injected_before(l, l.len() as int, p.1),
    !tid_returned_ready_before(l, l.len() as int, p.1),
{
  assert(inv_map.contains_key(p.1));
  assert(gslab(inv_map).contains_key(p.1));
}

pub proof fn log_ghosts_below_fresh(l: Log, next_ghost: nat)
  requires log_ghosts_below(l, next_ghost),
  ensures !tid_was_injected_before(l, l.len() as int, next_ghost),
{
  if tid_was_injected_before(l, l.len() as int, next_ghost) {
    let j = choose |j: int| 0 <= j < l.len() as int &&
      is_pop_injection_at(l, j) &&
      get_pop_injection_task(l[j]).is_some() &&
      get_pop_injection_task(l[j]).unwrap().id == next_ghost;
    assert(get_pop_injection_task(l[j]).unwrap().id < next_ghost);
  }
}

// Appending an event that is not a successful PopInjection keeps
// log_ghosts_below.
pub proof fn log_ghosts_below_non_injection(l1: Log, l2: Log, next_ghost: nat)
  requires
    log_ghosts_below(l1, next_ghost),
    l2.len() >= l1.len(),
    l1 =~= l2.subrange(0, l1.len() as int),
    forall |k: int| l1.len() <= k < l2.len() ==>
      !is_pop_injection_at(l2, k) || !#[trigger] get_pop_injection_task(l2[k]).is_some(),
  ensures
    log_ghosts_below(l2, next_ghost),
{
  assert forall |j: int| 0 <= j < l2.len() && is_pop_injection_at(l2, j) &&
    #[trigger] get_pop_injection_task(l2[j]).is_some() implies
      get_pop_injection_task(l2[j]).unwrap().id < next_ghost
  by {
    if j < l1.len() { assert(l2[j] == l1[j]); }
  }
}

// Appending a successful PopInjection of the counter's value, then bumping
// the counter, keeps log_ghosts_below.
pub proof fn log_ghosts_below_injection(l1: Log, l2: Log, next_ghost: nat)
  requires
    log_ghosts_below(l1, next_ghost),
    l2.len() == l1.len() + 1,
    l1 =~= l2.subrange(0, l1.len() as int),
    get_pop_injection_task(l2[l1.len() as int]).is_some() ==>
      get_pop_injection_task(l2[l1.len() as int]).unwrap().id == next_ghost,
  ensures
    log_ghosts_below(l2, next_ghost + 1),
{
  assert forall |j: int| 0 <= j < l2.len() && is_pop_injection_at(l2, j) &&
    #[trigger] get_pop_injection_task(l2[j]).is_some() implies
      get_pop_injection_task(l2[j]).unwrap().id < next_ghost + 1
  by {
    if j < l1.len() { assert(l2[j] == l1[j]); }
  }
}

pub proof fn gslab_insert(inv_map: Map<nat, TID>, g: nat, r: TID)
  ensures gslab(inv_map.insert(g, r)) == gslab(inv_map).insert(g, TaskView { id: g }),
{
  assert(gslab(inv_map.insert(g, r)) =~= gslab(inv_map).insert(g, TaskView { id: g }));
}

pub proof fn gslab_remove(inv_map: Map<nat, TID>, g: nat)
  ensures gslab(inv_map.remove(g)) == gslab(inv_map).remove(g),
{
  assert(gslab(inv_map.remove(g)) =~= gslab(inv_map).remove(g));
}

// Inserting a task at an exec ID that is not live, under the counter's
// current value, then bumping the counter, keeps ghost_ids_wf.
pub proof fn ghost_ids_insert_fresh(
  live_map: Map<TID, nat>, inv_map: Map<nat, TID>, next_ghost: nat,
  slab: IMap<TID, TaskView>, r: TID, v: TaskView,
)
  requires
    ghost_ids_wf(live_map, inv_map, next_ghost, slab),
    !slab.contains_key(r),
  ensures
    ghost_ids_wf(live_map.insert(r, next_ghost), inv_map.insert(next_ghost, r), next_ghost + 1,
      slab.insert(r, v)),
{
  assert(!live_map.contains_key(r));
  assert(!inv_map.contains_key(next_ghost)) by {
    if inv_map.contains_key(next_ghost) {
      assert(live_map[inv_map[next_ghost]] < next_ghost);
    }
  }
}

// Removing a live task (it returned Ready) keeps ghost_ids_wf.
pub proof fn ghost_ids_remove(
  live_map: Map<TID, nat>, inv_map: Map<nat, TID>, next_ghost: nat,
  slab: IMap<TID, TaskView>, r: TID,
)
  requires
    ghost_ids_wf(live_map, inv_map, next_ghost, slab),
    live_map.contains_key(r),
  ensures
    ghost_ids_wf(live_map.remove(r), inv_map.remove(live_map[r]), next_ghost, slab.remove(r)),
{
}

// Data invariant: the exec-side TID ledger mirrors the log's pop-injection
// history exactly. This is what turns the old pop_injection freshness AXIOM
// into a machine-checked runtime check: !ledger.spec_has(tid) at the moment
// of a pop is, by this coupling, !tid_was_injected_before.
pub open spec fn ledger_matches_log(ledger: crate::collections::TidLedger, l: Log) -> bool {
  forall |t: TID| ledger.spec_has(t) <==> tid_was_injected_before(l, l.len() as int, t)
}

// Appending an event that is not a successful PopInjection leaves the
// pop-injection history — and hence the ledger coupling — untouched.
pub proof fn ledger_preserved_by_non_pop(ledger: crate::collections::TidLedger, l1: Log, l2: Log)
  requires
    ledger_matches_log(ledger, l1),
    l2.len() == l1.len() + 1,
    forall |k: int| 0 <= k < l1.len() ==> l2[k] == l1[k],
    !is_pop_injection_at(l2, l1.len() as int) ||
      !get_pop_injection_task(l2[l1.len() as int]).is_some(),
  ensures ledger_matches_log(ledger, l2),
{
  assert forall |t: TID| ledger.spec_has(t) <==>
    tid_was_injected_before(l2, l2.len() as int, t)
  by {
    if tid_was_injected_before(l2, l2.len() as int, t) {
      let j = choose |j: int| #![trigger l2[j]] 0 <= j < l2.len() &&
        is_pop_injection_at(l2, j) &&
        get_pop_injection_task(l2[j]).is_some() &&
        get_pop_injection_task(l2[j]).unwrap().id == t;
      assert(j < l1.len());
      assert(l1[j] == l2[j]);
      assert(tid_was_injected_before(l1, l1.len() as int, t));
    }
    if tid_was_injected_before(l1, l1.len() as int, t) {
      let j = choose |j: int| #![trigger l1[j]] 0 <= j < l1.len() &&
        is_pop_injection_at(l1, j) &&
        get_pop_injection_task(l1[j]).is_some() &&
        get_pop_injection_task(l1[j]).unwrap().id == t;
      assert(l2[j] == l1[j]);
      assert(tid_was_injected_before(l2, l2.len() as int, t));
    }
  }
}

// A successful PopInjection of `tid` plus marking `tid` in the ledger
// re-establishes the coupling.
pub proof fn ledger_updated_by_pop_some(
  old_ledger: crate::collections::TidLedger,
  new_ledger: crate::collections::TidLedger,
  l1: Log, l2: Log, tid: TID,
)
  requires
    ledger_matches_log(old_ledger, l1),
    forall |t: TID| new_ledger.spec_has(t) <==> (old_ledger.spec_has(t) || t == tid),
    l2.len() == l1.len() + 1,
    forall |k: int| 0 <= k < l1.len() ==> l2[k] == l1[k],
    is_pop_injection_at(l2, l1.len() as int),
    get_pop_injection_task(l2[l1.len() as int]).is_some(),
    get_pop_injection_task(l2[l1.len() as int]).unwrap().id == tid,
  ensures ledger_matches_log(new_ledger, l2),
{
  assert forall |t: TID| new_ledger.spec_has(t) <==>
    tid_was_injected_before(l2, l2.len() as int, t)
  by {
    if t == tid {
      assert(is_pop_injection_at(l2, l1.len() as int));
      assert(tid_was_injected_before(l2, l2.len() as int, t));
    } else {
      if tid_was_injected_before(l2, l2.len() as int, t) {
        let j = choose |j: int| #![trigger l2[j]] 0 <= j < l2.len() &&
          is_pop_injection_at(l2, j) &&
          get_pop_injection_task(l2[j]).is_some() &&
          get_pop_injection_task(l2[j]).unwrap().id == t;
        if j < l1.len() {
          assert(l1[j] == l2[j]);
          assert(tid_was_injected_before(l1, l1.len() as int, t));
        } else {
          assert(j == l1.len());
          assert(false);
        }
      }
      if tid_was_injected_before(l1, l1.len() as int, t) {
        let j = choose |j: int| #![trigger l1[j]] 0 <= j < l1.len() &&
          is_pop_injection_at(l1, j) &&
          get_pop_injection_task(l1[j]).is_some() &&
          get_pop_injection_task(l1[j]).unwrap().id == t;
        assert(l2[j] == l1[j]);
        assert(tid_was_injected_before(l2, l2.len() as int, t));
      }
    }
  }
}

// E4 gives: a task never popped from injection can never have returned Ready
// (every PollTask was preceded by its PopInjection). This is what lets the
// single-bitmap ledger discharge BOTH freshness conjuncts of a pop.
pub proof fn not_injected_implies_not_ready(l: Log, tid: TID)
  requires
    inv_valid_task_polling(l),
    !tid_was_injected_before(l, l.len() as int, tid),
  ensures !tid_returned_ready_before(l, l.len() as int, tid),
{
  if tid_returned_ready_before(l, l.len() as int, tid) {
    let k = choose |k: int| #![trigger l[k]] 0 <= k < l.len() &&
      is_poll_task_at(l, k) &&
      get_poll_task_id(l[k]) == tid &&
      get_poll_result(l[k]) == PollResult::<()>::Ready(());
    assert(tid_was_injected_before(l, k, tid));
    let j = choose |j: int| #![trigger l[j]] 0 <= j < k &&
      is_pop_injection_at(l, j) &&
      get_pop_injection_task(l[j]).is_some() &&
      get_pop_injection_task(l[j]).unwrap().id == tid;
    assert(tid_was_injected_before(l, l.len() as int, tid));
  }
}

// Coupling survives any extension that contains no successful PopInjection.
pub proof fn ledger_recover_no_new_pops(ledger: crate::collections::TidLedger, l1: Log, l2: Log)
  requires
    ledger_matches_log(ledger, l1),
    l1.len() <= l2.len(),
    l1 =~= l2.subrange(0, l1.len() as int),
    forall |k: int| #![trigger l2[k]] l1.len() as int <= k < l2.len() ==>
      !is_pop_injection_at(l2, k) || !get_pop_injection_task(l2[k]).is_some(),
  ensures ledger_matches_log(ledger, l2),
{
  assert forall |t: TID| ledger.spec_has(t) <==>
    tid_was_injected_before(l2, l2.len() as int, t)
  by {
    if tid_was_injected_before(l2, l2.len() as int, t) {
      let j = choose |j: int| #![trigger l2[j]] 0 <= j < l2.len() &&
        is_pop_injection_at(l2, j) &&
        get_pop_injection_task(l2[j]).is_some() &&
        get_pop_injection_task(l2[j]).unwrap().id == t;
      assert(j < l1.len());
      assert(l1[j] == l2[j]);
      assert(tid_was_injected_before(l1, l1.len() as int, t));
    }
    if tid_was_injected_before(l1, l1.len() as int, t) {
      let j = choose |j: int| #![trigger l1[j]] 0 <= j < l1.len() &&
        is_pop_injection_at(l1, j) &&
        get_pop_injection_task(l1[j]).is_some() &&
        get_pop_injection_task(l1[j]).unwrap().id == t;
      assert(l2[j] == l1[j]);
      assert(tid_was_injected_before(l2, l2.len() as int, t));
    }
  }
}

// E4 survives any extension that contains no PollTask events.
pub proof fn e4_recover_no_new_polls(l1: Log, l2: Log)
  requires
    inv_valid_task_polling(l1),
    l1.len() <= l2.len(),
    l1 =~= l2.subrange(0, l1.len() as int),
    forall |k: int| #![trigger l2[k]] l1.len() as int <= k < l2.len() ==>
      !is_poll_task_at(l2, k),
  ensures inv_valid_task_polling(l2),
{
  assert forall |i: int| is_poll_task_at(l2, i) implies ({
    let tid = get_poll_task_id(l2[i]);
    let result = get_poll_result(l2[i]);
    tid_was_injected_before(l2, i, tid) &&
    (result == PollResult::<()>::Invalid <==> tid_is_invalid(l2, i, tid))
  }) by {
    assert(0 <= i < l2.len());
    assert(i < l1.len());
    assert(l2[i] == l1[i]);
    assert(is_poll_task_at(l1, i));
    let tid = get_poll_task_id(l1[i]);
    assert(tid_was_injected_before(l1, i, tid));
    assert(tid_was_injected_before(l2, i, tid)) by {
      let j = choose |j: int| #![trigger l1[j]] 0 <= j < i &&
        is_pop_injection_at(l1, j) &&
        get_pop_injection_task(l1[j]).is_some() &&
        get_pop_injection_task(l1[j]).unwrap().id == tid;
      assert(l2[j] == l1[j]);
    }
    tid_invalid_prefix_agree_upto(l1, l2, i, tid);
  }
}

// tid_is_invalid at i agrees between two logs that agree on [0, i).
pub proof fn tid_invalid_prefix_agree_upto(l1: Log, l2: Log, i: int, tid: TID)
  requires
    0 <= i <= l1.len(),
    i <= l2.len(),
    forall |k: int| 0 <= k < i ==> l2[k] == l1[k],
  ensures tid_is_invalid(l2, i, tid) <==> tid_is_invalid(l1, i, tid),
{
  assert(tid_was_injected_before(l2, i, tid) <==> tid_was_injected_before(l1, i, tid)) by {
    if tid_was_injected_before(l2, i, tid) {
      let j = choose |j: int| #![trigger l2[j]] 0 <= j < i &&
        is_pop_injection_at(l2, j) &&
        get_pop_injection_task(l2[j]).is_some() &&
        get_pop_injection_task(l2[j]).unwrap().id == tid;
      assert(l1[j] == l2[j]);
    }
    if tid_was_injected_before(l1, i, tid) {
      let j = choose |j: int| #![trigger l1[j]] 0 <= j < i &&
        is_pop_injection_at(l1, j) &&
        get_pop_injection_task(l1[j]).is_some() &&
        get_pop_injection_task(l1[j]).unwrap().id == tid;
      assert(l2[j] == l1[j]);
    }
  }
  assert(tid_returned_ready_before(l2, i, tid) <==> tid_returned_ready_before(l1, i, tid)) by {
    if tid_returned_ready_before(l2, i, tid) {
      let k = choose |k: int| #![trigger l2[k]] 0 <= k < i &&
        is_poll_task_at(l2, k) &&
        get_poll_task_id(l2[k]) == tid &&
        get_poll_result(l2[k]) == PollResult::<()>::Ready(());
      assert(l1[k] == l2[k]);
    }
    if tid_returned_ready_before(l1, i, tid) {
      let k = choose |k: int| #![trigger l1[k]] 0 <= k < i &&
        is_poll_task_at(l1, k) &&
        get_poll_task_id(l1[k]) == tid &&
        get_poll_result(l1[k]) == PollResult::<()>::Ready(());
      assert(l2[k] == l1[k]);
    }
  }
}

// E4 survives appending a PollTask event that itself satisfies E4's clauses.
pub proof fn e4_preserved_by_good_poll_push(l1: Log, l2: Log)
  requires
    inv_valid_task_polling(l1),
    l2.len() == l1.len() + 1,
    forall |k: int| 0 <= k < l1.len() ==> l2[k] == l1[k],
    is_poll_task_at(l2, l1.len() as int),
    tid_was_injected_before(l2, l1.len() as int, get_poll_task_id(l2[l1.len() as int])),
    (get_poll_result(l2[l1.len() as int]) == PollResult::<()>::Invalid <==>
      tid_is_invalid(l2, l1.len() as int, get_poll_task_id(l2[l1.len() as int]))),
  ensures inv_valid_task_polling(l2),
{
  assert forall |i: int| is_poll_task_at(l2, i) implies ({
    let tid = get_poll_task_id(l2[i]);
    let result = get_poll_result(l2[i]);
    tid_was_injected_before(l2, i, tid) &&
    (result == PollResult::<()>::Invalid <==> tid_is_invalid(l2, i, tid))
  }) by {
    if i < l1.len() {
      assert(l2[i] == l1[i]);
      assert(is_poll_task_at(l1, i));
      let tid = get_poll_task_id(l1[i]);
      assert(tid_was_injected_before(l1, i, tid));
      assert(tid_was_injected_before(l2, i, tid)) by {
        let j = choose |j: int| #![trigger l1[j]] 0 <= j < i &&
          is_pop_injection_at(l1, j) &&
          get_pop_injection_task(l1[j]).is_some() &&
          get_pop_injection_task(l1[j]).unwrap().id == tid;
        assert(l2[j] == l1[j]);
      }
      tid_invalid_prefix_agree_upto(l1, l2, i, tid);
    }
  }
}

// E4 survives appending any non-PollTask event.
pub proof fn e4_preserved_by_non_poll_push(l1: Log, l2: Log)
  requires
    inv_valid_task_polling(l1),
    l2.len() == l1.len() + 1,
    forall |k: int| 0 <= k < l1.len() ==> l2[k] == l1[k],
    !is_poll_task_at(l2, l1.len() as int),
  ensures inv_valid_task_polling(l2),
{
  assert forall |i: int| is_poll_task_at(l2, i) implies ({
    let tid = get_poll_task_id(l2[i]);
    let result = get_poll_result(l2[i]);
    tid_was_injected_before(l2, i, tid) &&
    (result == PollResult::<()>::Invalid <==> tid_is_invalid(l2, i, tid))
  }) by {
    assert(i < l1.len());
    assert(l2[i] == l1[i]);
    assert(is_poll_task_at(l1, i));
    let tid = get_poll_task_id(l1[i]);
    assert(tid_was_injected_before(l1, i, tid));
    assert forall |j: int| 0 <= j < i implies l2[j] == l1[j] by {}
    assert(tid_was_injected_before(l2, i, tid)) by {
      let j = choose |j: int| #![trigger l1[j]] 0 <= j < i &&
        is_pop_injection_at(l1, j) &&
        get_pop_injection_task(l1[j]).is_some() &&
        get_pop_injection_task(l1[j]).unwrap().id == tid;
      assert(l2[j] == l1[j]);
    }
    assert(tid_is_invalid(l2, i, tid) <==> tid_is_invalid(l1, i, tid)) by {
      tid_invalid_prefix_agree(l1, l2, i, tid);
    }
  }
}

// tid_is_invalid at position i only inspects the prefix before i.
pub proof fn tid_invalid_prefix_agree(l1: Log, l2: Log, i: int, tid: TID)
  requires
    0 <= i <= l1.len(),
    l2.len() >= l1.len(),
    forall |k: int| 0 <= k < l1.len() ==> l2[k] == l1[k],
  ensures tid_is_invalid(l2, i, tid) <==> tid_is_invalid(l1, i, tid),
{
  assert(tid_was_injected_before(l2, i, tid) <==> tid_was_injected_before(l1, i, tid)) by {
    if tid_was_injected_before(l2, i, tid) {
      let j = choose |j: int| #![trigger l2[j]] 0 <= j < i &&
        is_pop_injection_at(l2, j) &&
        get_pop_injection_task(l2[j]).is_some() &&
        get_pop_injection_task(l2[j]).unwrap().id == tid;
      assert(l1[j] == l2[j]);
    }
    if tid_was_injected_before(l1, i, tid) {
      let j = choose |j: int| #![trigger l1[j]] 0 <= j < i &&
        is_pop_injection_at(l1, j) &&
        get_pop_injection_task(l1[j]).is_some() &&
        get_pop_injection_task(l1[j]).unwrap().id == tid;
      assert(l2[j] == l1[j]);
    }
  }
  assert(tid_returned_ready_before(l2, i, tid) <==> tid_returned_ready_before(l1, i, tid)) by {
    if tid_returned_ready_before(l2, i, tid) {
      let k = choose |k: int| #![trigger l2[k]] 0 <= k < i &&
        is_poll_task_at(l2, k) &&
        get_poll_task_id(l2[k]) == tid &&
        get_poll_result(l2[k]) == PollResult::<()>::Ready(());
      assert(l1[k] == l2[k]);
    }
    if tid_returned_ready_before(l1, i, tid) {
      let k = choose |k: int| #![trigger l1[k]] 0 <= k < i &&
        is_poll_task_at(l1, k) &&
        get_poll_task_id(l1[k]) == tid &&
        get_poll_result(l1[k]) == PollResult::<()>::Ready(());
      assert(l2[k] == l1[k]);
    }
  }
}

}
