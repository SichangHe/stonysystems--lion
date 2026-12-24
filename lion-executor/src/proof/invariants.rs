use vstd::prelude::*;
use crate::spec::log::*;
use crate::spec::fifo_queue::*;
use crate::types::{TID, TaskView, PollResult};
use crate::framework::action_safety::*;
use crate::framework::local_liveness::*;

// ---------------------------------------------------------------------------
// Invariant templates (paper Listing 4): each executor property is an instance
// of ActionSafety<Log> or LocalLiveness<Log>, shared via lion-executor-spec.
// Those about whole ticks have an inlined form inv_* below, equal by eq_*. Those about
// single events are checked when the event is logged: see log_steps.
// ---------------------------------------------------------------------------

// action-safety instances (shared; ghost-gated — these are spec fns, absent
// from plain cargo builds)
#[cfg(verus_keep_ghost)]
pub use lion_executor_spec::invariants::fifo_task_selection::{
  fifo_task_selection, found_empty_in_tick, first_stolen_is_polled, steals_when_empty, stolen_task_runs_next, thieves_take_the_first};
#[cfg(verus_keep_ghost)]
pub use lion_executor_spec::invariants::valid_task_polling::valid_task_polling;
#[cfg(verus_keep_ghost)]
pub use lion_executor_spec::invariants::poll_within_tick::poll_within_tick;
#[cfg(verus_keep_ghost)]
pub use lion_executor_spec::invariants::tick_has_park::tick_has_park;
#[cfg(verus_keep_ghost)]
pub use lion_executor_spec::invariants::tick_has_all_turns::*;

// local-liveness instances (shared)
#[cfg(verus_keep_ghost)]
pub use lion_executor_spec::invariants::tick_polls_if_runnable::tick_polls_if_runnable;

// helper predicates shared with the templates
#[cfg(verus_keep_ghost)]
pub use lion_executor_spec::invariants::valid_task_polling::{
  tid_was_spawned_before, tid_returned_ready_before, tid_is_invalid};

verus! {

// E2: TICK_POLLS_IF_RUNNABLE
// If the FIFO queue is non-empty at tick_begin, then a PollTask occurs before tick_end, or the worker sees that a task was stolen
pub open spec fn inv_tick_polls_if_runnable(l: Log) -> bool {
  forall |i: int|
    is_tick_begin_at(l, i) && has_live_entry(l, i) ==>
    exists |j: int| #![auto]
      j > i && (is_poll_task_at(l, j) || is_stolen_at(l, j)) &&
      (forall |k: int| i < k < j ==> !#[trigger] is_tick_end_at(l, k))
}

// E3: Every PollTask has a preceding tick_begin (polls only happen within ticks)
pub open spec fn inv_poll_within_tick(l: Log) -> bool {
  forall |i: int| is_poll_task_at(l, i) ==>
    exists |tb: int| #![auto]
      0 <= tb < i && is_tick_begin_at(l, tb) &&
      no_tick_begin_between(l, tb, i)
}

// E5: Every tick contains a park
pub open spec fn inv_tick_has_park(l: Log) -> bool {
  forall |i: int| is_tick_end_at(l, i) ==>
    exists |p: int| #![auto]
      0 <= p < i && is_park_at(l, p) &&
      no_tick_begin_between(l, p, i)
}

// Per-property equivalence helpers: each template instance is logically the
// same predicate as the matching inlined inv_*. We prove both directions
// pointwise: a single closure application (p.acceptance)(l, i) beta-reduces to
// the underlying predicate, which lets the two foralls line up index by index.

pub proof fn eq_tick_polls_if_runnable(l: Log)
  ensures local_liveness_satisfied(tick_polls_if_runnable(), l) <==> inv_tick_polls_if_runnable(l)
{
  let p = tick_polls_if_runnable();
  if local_liveness_satisfied(p, l) {
    assert forall |i: int| is_tick_begin_at(l, i) && has_live_entry(l, i) implies
      (exists |j: int| #![auto] j > i && (is_poll_task_at(l, j) || is_stolen_at(l, j)) &&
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
      let j = choose |j: int| #![auto] j > i && (is_poll_task_at(l, j) || is_stolen_at(l, j)) &&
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

/// All rules that the log follows between two ticks. `per_tick`: how many turns a tick has.
pub open spec fn executor_inv(l: Log, per_tick: nat) -> bool {
  &&& action_safety_satisfied(tick_has_park(), l)
  &&& action_safety_satisfied(tick_has_all_turns(per_tick), l)
  &&& local_liveness_satisfied(tick_polls_if_runnable(), l)
  &&& action_safety_satisfied(poll_within_tick(), l)
  &&& action_safety_satisfied(valid_task_polling(), l)
  &&& action_safety_satisfied(fifo_task_selection(), l)
  &&& action_safety_satisfied(finds_what_waits(), l)
  &&& action_safety_satisfied(thieves_take_the_first(), l)
  &&& action_safety_satisfied(steals_when_empty(), l)
  &&& action_safety_satisfied(stolen_task_runs_next(), l)
}

}
