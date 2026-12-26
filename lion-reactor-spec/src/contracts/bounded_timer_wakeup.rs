use vstd::prelude::*;
use crate::log::*;
use crate::events::*;
use lion_framework_spec::async_contract::*;

verus! {

// The contract of a timer: once the reactor has seen the clock at its deadline, its waker was called.
//
// It is about one registration, named by its place i in the log, not about a resource ID. So an ID may be used
// again. How many rounds pass until the clock is there is an assumption of the theorem: see
// `deadline_comes_within` in lion-liveness.

/// A timer was registered at i.
pub open spec fn trigger_at(l: Log, i: int) -> bool {
  0 <= i < l.len() && is_succ_register_timer_at(l, i)
}

/// A wake with the ID and waker of the timer registered at i. If it holds of a log, it holds of each longer one.
pub open spec fn response_at(l: Log, i: int) -> bool {
  0 <= i < l.len() &&
  exists |w: int|
    #![trigger l[w]]
    0 <= w < l.len() &&
    is_wake_task_at(l, w) &&
    get_wake_task_source_rid(l[w]) == get_register_timer_rid(l[i]) &&
    get_wake_task_waker(l[w]) == get_register_timer_waker(l[i])
}

/// The task did not take the timer away, and the clock has reached its deadline. Two looks at the clock may
/// show the same time.
pub open spec fn assumption_at(l: Log, i: int) -> bool {
  crate::invariants::wake_on_expired::timer_not_deregistered_through(l, i, l.len() as int) &&
  get_register_timer_deadline(l[i]) <= max_timestamp_up_to(l, l.len() as int)
}

pub open spec fn bounded_timer_wakeup_at() -> AsyncContract<Log, int> {
  AsyncContract {
    acceptance: |l: Log, i: int| trigger_at(l, i),
    fulfillment: |l: Log, i: int| response_at(l, i),
    assumption: |l: Log, i: int| assumption_at(l, i),
  }
}

}
