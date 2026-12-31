use crate::program::*;
use lion_liveness::composed::spec::types::TaskId;
use lion_liveness::in_time::{program::*, program_proof::*, state::*, theorem::*};
use lion_liveness::stealing::spec::{state::*, steps::keeps_the_rules};
use lion_liveness::utilities::spec::events::UID;
use vstd::prelude::*;

// THE PROGRAM FINISHES IN TIME. The user writes this, too.

verus! {

/// Task 1 is finished so long after it was spawned.
pub open spec fn time_1(run: TimedRun, limits: TimeLimits) -> nat {
  time_to_finish(run, TimeLimits { max_wait_time: 0, ..limits })
}

/// How long task 2 waits, follows from the program: until task 1 is spawned, and until that is finished.
pub open spec fn limits_2(run: TimedRun, limits: TimeLimits, max_spawn_time: nat) -> TimeLimits {
  TimeLimits { max_wait_time: max_spawn_time + time_1(run, limits), ..limits }
}

/// A run of this program. It begins when task t2 is spawned. Task t1 is spawned at moment s; t2 may be polled before that.
///
/// ASSUMED: that t1 is the task that runs `task_1`, and t2 the one that runs `task_2`. The user chooses `max_tick_time`, `max_local_q` and
/// `max_spawn_time`. That 2 polls suffice, follows from the program.
pub open spec fn is_run_of_the_program(
  run: TimedRun, t1: TaskId, t2: TaskId, s: int, c: UID, input: u64, limits: TimeLimits, max_spawn_time: nat,
) -> bool {
  &&& 0 <= s < run.len() && run[s].time <= run[0].time + max_spawn_time
  &&& runs_from_the_start(run, t2, limits_2(run, limits, max_spawn_time), promise_2(c))
  &&& runs_from_the_start(later(run, s), t1, TimeLimits { max_wait_time: 0, ..limits }, promise_1(input, c))
  &&& channel_keeps_its_promises(run, t1, t2, c)
  &&& run[0].state.limits.max_polls == 2 && limits.max_tick_time > 0
}

/// When it was spawned and its time has passed, task 1 is finished, and has sent.
proof fn task_1_has_sent(
  run: TimedRun, t1: TaskId, t2: TaskId, s: int, c: UID, input: u64, limits: TimeLimits, max_spawn_time: nat, i: int,
)
  requires
    is_run_of_the_program(run, t1, t2, s, c, input, limits, max_spawn_time),
    0 <= i < run.len(),
    run[i].time >= run[0].time + max_spawn_time + time_1(run, limits),
  ensures
    is_finished(run[i].state, t1) && sent_and_ended(run[i].state, t1, c),
    has_right_answer(entries_of(run[i].state.tasks[t1]), input),
{
  hide(runs_from_the_start);
  hide(channel_keeps_its_promises);
  let limits_1 = TimeLimits { max_wait_time: 0, ..limits };
  let of_1 = later(run, s);
  assert(of_1.len() == run.len() - s && of_1[0] == run[s]);
  assert(time_goes_on(run) && keeps_the_rules(states(run))) by { reveal(runs_from_the_start); }
  states_have_same_limits(run, s);
  sum_of_times(run, limits, max_spawn_time);
  assert(time_1(of_1, limits) == time_1(run, limits));
  if i < s { time_only_grows(run, i, s); }
  assert(of_1[i - s] == run[i]);
  finishes_without_waiting(of_1, t1, limits_1, promise_1(input, c), i - s);
  a_finished_task_has_sent(of_1, t1, limits_1, promise_1(input, c), c, i - s);
}

/// The sum of all the waits.
pub proof fn sum_of_times(run: TimedRun, limits: TimeLimits, max_spawn_time: nat)
  requires
    run[0].state.limits.max_polls == 2,
  ensures
    time_to_finish(run, limits_2(run, limits, max_spawn_time))
      == limits.max_tick_time * (18 * (run[0].state.limits.max_local_q + 1) + 12) + 2 * max_spawn_time,
    limits.max_tick_time <= time_1(run, limits),
    max_spawn_time + time_1(run, limits) <= time_to_finish(run, limits_2(run, limits, max_spawn_time)),
{
  let (t, q) = (limits.max_tick_time, run[0].state.limits.max_local_q);
  assert(2 * t * (q + 1) == 2 * (t * (q + 1))) by (nonlinear_arith);
  assert(t * (18 * (q + 1) + 12) == 18 * (t * (q + 1)) + 12 * t) by (nonlinear_arith);
}

pub proof fn the_program_finishes(
  run: TimedRun, t1: TaskId, t2: TaskId, s: int, c: UID, input: u64, limits: TimeLimits, max_spawn_time: nat, j: int,
)
  requires
    is_run_of_the_program(run, t1, t2, s, c, input, limits, max_spawn_time),
    0 <= j < run.len(),
    run[j].time >= run[0].time + limits.max_tick_time * (18 * (run[0].state.limits.max_local_q + 1) + 12) + 2 * max_spawn_time,
  ensures
    is_finished(run[j].state, t2),
    is_finished(run[j].state, t1) && has_right_answer(entries_of(run[j].state.tasks[t1]), input),
{
  hide(runs_from_the_start);
  hide(channel_keeps_its_promises);
  sum_of_times(run, limits, max_spawn_time);
  assert forall |i: int| 0 <= i < run.len() && #[trigger] run[i].time >= run[0].time + limits_2(run, limits, max_spawn_time).max_wait_time
    implies sent_and_ended(run[i].state, t1, c) by {
    task_1_has_sent(run, t1, t2, s, c, input, limits, max_spawn_time, i);
  }
  task_1_has_sent(run, t1, t2, s, c, input, limits, max_spawn_time, j);
  finishes_after_the_sender(run, t1, t2, limits_2(run, limits, max_spawn_time), promise_2(c), c, j);
}

}
