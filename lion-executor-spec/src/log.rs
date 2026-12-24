use vstd::prelude::*;
use crate::types::*;
use crate::events::*;

verus! {

pub type Log = Seq<ExecutorEvent>;

// === Basic log predicates ===

pub open spec fn is_tick_begin_at(l: Log, i: int) -> bool {
  0 <= i < l.len() && is_tick_begin(l[i])
}

pub open spec fn is_tick_end_at(l: Log, i: int) -> bool {
  0 <= i < l.len() && is_tick_end(l[i])
}

pub open spec fn is_poll_task_at(l: Log, i: int) -> bool {
  0 <= i < l.len() && is_poll_task(l[i])
}

pub open spec fn is_park_at(l: Log, i: int) -> bool {
  0 <= i < l.len() && is_park(l[i])
}

pub open spec fn is_found_empty_at(l: Log, i: int) -> bool {
  0 <= i < l.len() && is_found_empty(l[i])
}

// === Joining the queue ===

/// The event at i put tid into the queue.
pub open spec fn task_joins_at(l: Log, i: int, tid: TID) -> bool {
  0 <= i < l.len() && joins(l[i], tid)
}

pub open spec fn is_waking_at(l: Log, i: int, tid: TID) -> bool {
  0 <= i < l.len() && l[i] == ExecutorEvent::Queue(QueueEvent::Waking(tid))
}

/// tid is on its way into the queue: a thread won its wake and has not put it there yet.
pub open spec fn on_its_way(l: Log, tid: TID) -> bool {
  exists |w: int| #[trigger] is_waking_at(l, w, tid) && !joins_after(l, w, tid)
}

/// tid joins, as woken, after event w.
pub open spec fn joins_after(l: Log, w: int, tid: TID) -> bool {
  exists |j: int| w < j < l.len()
    && #[trigger] l[j] == ExecutorEvent::Queue(QueueEvent::Joined(Joined { id: tid, how: How::Woken }))
}

// === Tick window helpers ===

pub open spec fn no_tick_begin_between(l: Log, start: int, end: int) -> bool {
  forall |k: int| start < k <= end ==> !is_tick_begin_at(l, k)
}

pub open spec fn no_tick_end_between(l: Log, start: int, end: int) -> bool {
  forall |k: int| start < k < end ==> !is_tick_end_at(l, k)
}

// === Poll result predicates ===

pub open spec fn is_poll_task_for_id_at(l: Log, i: int, tid: TID) -> bool {
  is_poll_task_at(l, i) && get_poll_task_id(l[i]) == tid
}

pub open spec fn is_poll_pending_for_id_at(l: Log, i: int, tid: TID) -> bool {
  is_poll_task_for_id_at(l, i, tid) && get_poll_result(l[i]) == PollResult::<()>::Pending
}

pub open spec fn is_poll_ready_for_id_at(l: Log, i: int, tid: TID) -> bool {
  is_poll_task_for_id_at(l, i, tid) && get_poll_result(l[i]) == PollResult::<()>::Ready(())
}

// === Tick cycle helpers ===

pub open spec fn find_last_tick_begin(l: Log, i: int) -> int
  recommends 0 <= i < l.len()
  decreases i + 1 when i >= -1
{
  if i < 0 {
    -1
  } else if i < l.len() && is_tick_begin(l[i]) {
    i
  } else {
    find_last_tick_begin(l, i - 1)
  }
}

pub open spec fn has_poll_task_for_id_after(l: Log, tid: TID, start: int) -> bool {
  exists |i: int| #![trigger l[i]] start <= i < l.len() && is_poll_task_for_id_at(l, i, tid)
}

// === Last poll tracking ===

pub open spec fn has_poll_for_id(l: Log, tid: TID) -> bool {
  exists |i: int| #![trigger l[i]] 0 <= i < l.len() && is_poll_task_for_id_at(l, i, tid)
}

pub open spec fn last_poll_idx_for_id(l: Log, tid: TID) -> int {
  choose |i: int|
    0 <= i < l.len() &&
    is_poll_task_for_id_at(l, i, tid) &&
    forall |j: int| i < j < l.len() ==> !is_poll_task_for_id_at(l, j, tid)
}

pub open spec fn last_poll_is_pending(l: Log, tid: TID) -> bool {
  has_poll_for_id(l, tid) &&
  is_poll_pending_for_id_at(l, last_poll_idx_for_id(l, tid), tid)
}

// === TID Uniqueness ===

// At most one event names tid as spawned. The spawning thread takes the ID from a ghost
// counter that is never reused, so real runs satisfy this.
pub open spec fn tid_unique(l: Log, tid: TID) -> bool {
  forall |i: int, j: int|
    #![trigger l[i], l[j]]
    0 <= i < l.len() && 0 <= j < l.len() && spawns(l[i], tid) && spawns(l[j], tid) ==> i == j
}

// (The old `tid_unique_persistent` / `queue_length_bounded_persistent` /
// `queue_bound_holds` quantified over ALL log extensions and were constant
// false — an adversarial extension always exists. Removed; single-state forms
// live in lion-liveness's executor/proof/queue_bound_single_state.rs and the
// composed layer.)

// Trigger wrapper for single-state queue-bound predicates.
pub open spec fn fifo_queue_at_for_persistent(l: Log, i: int) -> Seq<TID> {
  crate::fifo_queue::fifo_queue_at(l, i)
}

// Count PollTask events in a range [start, end).
pub open spec fn count_poll_tasks_in_range(l: Log, start: int, end: int) -> nat
  decreases (if end > start { end - start } else { 0 }) as nat
{
  if start >= end || start < 0 || end > l.len() {
    0
  } else if is_poll_task_at(l, start) {
    1 + count_poll_tasks_in_range(l, start + 1, end)
  } else {
    count_poll_tasks_in_range(l, start + 1, end)
  }
}

// === Arrival predicates (paper: nested_liveness_v2.tex lines 221-227) ===

// Check if l' is a prefix-extension of l
pub open spec fn is_prefix_of(l: Log, l_prime: Log) -> bool {
  l.len() <= l_prime.len() &&
  l =~= l_prime.subrange(0, l.len() as int)
}

/// The events from start to before end are those of one whole tick.
pub open spec fn is_complete_tick_cycle(l: Log, start: int, end: int) -> bool {
  0 <= start < end && end <= l.len() &&
  is_tick_begin_at(l, start) &&
  is_tick_end_at(l, end - 1) &&
  (forall |k: int| start < k < end - 1 ==>
    !#[trigger] is_tick_begin_at(l, k) && !is_tick_end_at(l, k))
}

// Number of scheduler tick-ends in [start, end). Because each executor step's new content is EXACTLY ONE
// complete tick cycle (one Tick::End, the last event — see executor_progress /
// is_complete_tick_cycle), this counts the number of scheduler ticks elapsed over
// the range, which is the faithful "how long has the task waited" clock used by the
// bounded-arrival clause for wakes.
pub open spec fn count_tick_ends_between(l: Log, start: int, end: int) -> nat
  decreases (if end > start { end - start } else { 0 }) as nat
{
  if start >= end || start < 0 || end > l.len() {
    0
  } else if is_tick_end_at(l, start) {
    1 + count_tick_ends_between(l, start + 1, end)
  } else {
    count_tick_ends_between(l, start + 1, end)
  }
}

pub open spec fn count_tick_ends_after(l: Log, start: int) -> nat {
  count_tick_ends_between(l, start, l.len() as int)
}

}
