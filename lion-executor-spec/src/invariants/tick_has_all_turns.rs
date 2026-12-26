use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use crate::fifo_queue::fifo_queue_at;
use crate::log::*;
use lion_framework_spec::action_safety::*;

verus! {

// How long the worker goes on in a tick. A runtime is built with the number `per_tick` of turns
// that a tick has.

pub open spec fn finds_empty_between(l: Log, start: int, end: int) -> bool {
  exists |p: int| start <= p < end && #[trigger] is_found_empty_at(l, p)
}

/// A tick has all its turns, unless the worker finds the queue empty.
pub open spec fn tick_has_all_turns(per_tick: nat) -> ActionSafety<Log> {
  ActionSafety {
    acceptance: |l: Log, i: int| is_tick_end_at(l, i),
    validity: |l: Log, i: int| {
      let begin = find_last_tick_begin(l, i);
      finds_empty_between(l, begin, i) || count_poll_tasks_in_range(l, begin, i) >= per_tick
    },
  }
}

/// The worker finds nothing only if nothing waits there.
pub open spec fn finds_what_waits() -> ActionSafety<Log> {
  ActionSafety {
    acceptance: |l: Log, i: int| is_found_empty_at(l, i),
    validity: |l: Log, i: int| fifo_queue_at(l, i).len() == 0,
  }
}

}
