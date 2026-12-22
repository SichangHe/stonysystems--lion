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

// FIFO_TASK_SELECTION (weakened for reusable exec IDs): the queue holds ghost
// IDs in wake order, including entries of tasks that already finished. A
// PollTask(tid) uses up the queue's first `consumed` (>= 1) entries: all but
// the last belong to finished tasks (stale entries skipped silently); the last
// is tid's own entry, or a finished task's entry (tid ran through a stale entry
// whose exec ID it reuses). So every poll moves each waiting entry forward.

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

}
