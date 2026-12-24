use vstd::prelude::*;
use crate::events::*;
#[cfg(verus_keep_ghost)]
use crate::fifo_queue::fifo_queue_at;
use crate::log::*;
use crate::types::TID;
use lion_framework_spec::action_safety::*;

verus! {

// How often the worker looks at the global queue. A runtime is built with two numbers: it
// looks there first every `every` turns, and a tick has up to `per_tick` turns.

/// The worker looks at some point in [start, end), and still has nothing in the local queue then.
pub open spec fn looks_in_vain_between(l: Log, start: int, end: int) -> bool {
  exists |p: int| start <= p < end && #[trigger] is_take_global_at(l, p)
    && fifo_queue_at(l, p + 1).len() == 0
}

pub open spec fn looks_first_between(l: Log, start: int, end: int) -> bool {
  exists |p: int| start <= p < end && #[trigger] is_look_first_at(l, p)
}

/// A tick has all its turns, unless the local queue is empty even after a look at the global
/// queue.
pub open spec fn tick_looks_at_global(per_tick: nat) -> ActionSafety<Log> {
  ActionSafety {
    acceptance: |l: Log, i: int| is_tick_end_at(l, i),
    validity: |l: Log, i: int| {
      let begin = find_last_tick_begin(l, i);
      looks_in_vain_between(l, begin, i) || count_poll_tasks_in_range(l, begin, i) >= per_tick
    },
  }
}

/// Other threads' tasks are not held up by local ones: a poll without a look first has fewer
/// than `every` polls between the last look first and itself.
pub open spec fn looks_first_often(every: nat) -> ActionSafety<Log> {
  ActionSafety {
    acceptance: |l: Log, i: int| is_poll_task_at(l, i),
    validity: |l: Log, i: int| forall |start: int|
      0 <= start <= i && !looks_first_between(l, start, i)
      ==> #[trigger] count_poll_tasks_in_range(l, start, i) < every,
  }
}

/// How often tid yielded, less the looks that took it out of the global queue again: so many of
/// its yields still wait there.
pub open spec fn yields_waiting(l: Log, tid: TID) -> int
  decreases l.len(),
{
  if l.len() == 0 {
    0
  } else {
    let e = l.last();
    yields_waiting(l.drop_last(), tid)
      + if is_poll_task(e) && get_poll_task_id(e) == tid && get_poll_yielded(e) { 1int } else { 0 }
      - if takes_yield(e, tid) { 1int } else { 0 }
  }
}

pub open spec fn takes_yield(e: ExecutorEvent, tid: TID) -> bool {
  is_take_global(e) && get_global_entry(e) == Some(Joined { id: tid, how: How::Yielded })
}

/// The worker takes out no more yields than there were.
pub open spec fn takes_only_waiting_yields() -> ActionSafety<Log> {
  ActionSafety {
    acceptance: |l: Log, i: int| is_take_global_at(l, i)
      && (get_global_entry(l[i]) matches Some(entry) && entry.how is Yielded),
    validity: |l: Log, i: int| yields_waiting(l.take(i), (get_global_entry(l[i])->0).id) > 0,
  }
}

/// Local tasks are not held up by other threads' tasks: after a look first there are `every`
/// polls until the next, one of them of the task it may have brought.
pub open spec fn looks_first_rarely(every: nat) -> ActionSafety<Log> {
  ActionSafety {
    acceptance: |l: Log, i: int| is_look_first_at(l, i),
    validity: |l: Log, i: int| forall |p: int|
      0 <= p < i && #[trigger] is_look_first_at(l, p)
      ==> count_poll_tasks_in_range(l, p, i) >= every,
  }
}

}
