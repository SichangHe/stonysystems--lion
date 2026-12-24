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

/// The event names the first task in the queue. So a steal moves every other waiting entry forward by one.
pub open spec fn stolen_was_first(l: Log, i: int) -> bool {
  let q = fifo_queue_at(l, i);
  q.len() > 0 && l[i] == ExecutorEvent::Queue(QueueEvent::Stolen(q[0]))
}

pub open spec fn thieves_take_the_first() -> ActionSafety<Log> {
  ActionSafety {
    acceptance: |l: Log, i: int| is_stolen_at(l, i),
    validity: |l: Log, i: int| stolen_was_first(l, i),
  }
}

}
