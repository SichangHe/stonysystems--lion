use vstd::prelude::*;
use crate::log::*;
use crate::events::*;
use lion_framework_spec::action_safety::*;

// The FIFO queue model itself lives in crate::fifo_queue; re-exported here so
// consumers can keep addressing it through this invariant's module path.
// (verus_keep_ghost-gated: these are ghost items, absent from plain cargo builds.)
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
pub use crate::fifo_queue::{fifo_queue_at, fifo_queue_matches, poll_ok_at, drop_n, has_live_entry,
  fifo_queue_prefix_preserved, poll_ok_prefix, returned_ready_prefix, has_live_entry_prefix};

verus! {

// FIFO_TASK_SELECTION: Every PollTask uses up at least one entry from the front of
// the FIFO queue, so it moves every waiting entry forward; see poll_ok_at.

pub open spec fn action_fn(l: Log, i: int) -> bool {
  is_poll_task_at(l, i)
}

pub open spec fn validity_fn(l: Log, i: int) -> bool {
  poll_ok_at(l, i, get_poll_task_id(l[i]), get_poll_consumed(l[i]))
}

pub open spec fn fifo_task_selection() -> ActionSafety<Log> {
  ActionSafety {
    acceptance: |l: Log, i: int| action_fn(l, i),
    validity: |l: Log, i: int| validity_fn(l, i),
  }
}

/// A thief takes at least one task and at most all, and always the first ones. So a steal moves every other waiting entry forward.
pub open spec fn stolen_were_first(l: Log, i: int) -> bool {
  let q = fifo_queue_at(l, i);
  l[i] matches ExecutorEvent::Queue(QueueEvent::StolenBy { ids, .. }) && 1 <= ids.len() <= q.len()
    && ids == q.subrange(0, ids.len() as int)
}

pub open spec fn thieves_take_the_first() -> ActionSafety<Log> {
  ActionSafety {
    acceptance: |l: Log, i: int| is_stolen_at(l, i),
    validity: |l: Log, i: int| stolen_were_first(l, i),
  }
}

/// In this tick, before i, the worker looked and found its queue empty.
pub open spec fn found_empty_in_tick(l: Log, i: int) -> bool {
  exists |p: int| 0 <= p < i && #[trigger] is_found_empty_at(l, p) && no_tick_begin_between(l, p, i)
}

/// A worker steals only after it found its queue empty, in the same tick. Others may join its queue while it steals.
pub open spec fn steals_when_empty() -> ActionSafety<Log> {
  ActionSafety {
    acceptance: |l: Log, i: int| is_theft_at(l, i),
    validity: |l: Log, i: int| found_empty_in_tick(l, i),
  }
}

/// Right after a worker logs a steal, it logs the poll of the first task that it stole. This task was never in its queue, so the poll takes
/// nothing out of it. PLANNED, like the steal.
pub open spec fn first_stolen_is_polled(l: Log, i: int) -> bool {
  l[i] matches ExecutorEvent::Queue(QueueEvent::StolenFrom { first, .. })
    && (i + 1 < l.len() ==> is_poll_task_at(l, i + 1) && get_poll_task_id(l[i + 1]) == first && get_poll_consumed(l[i + 1]) == 0)
}

pub open spec fn stolen_task_runs_next() -> ActionSafety<Log> {
  ActionSafety {
    acceptance: |l: Log, i: int| is_theft_at(l, i),
    validity: |l: Log, i: int| first_stolen_is_polled(l, i),
  }
}

}
