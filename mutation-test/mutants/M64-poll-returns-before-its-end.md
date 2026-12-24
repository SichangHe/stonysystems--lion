crate: lion-executor
# M64 — a poll that returns before its end

**Target**: `LiveTasks::poll` in `types/task.rs`.
**Mutation**: it takes the ticket off its set, polls nothing, and returns `Pending` before `end_poll`. From a review.
**Violation**: no task ever runs, but the log has its polls.
**Predicted catch**: `LiveTasks::poll` promises a receipt of this task and this turn (`Polled`), and there is none to give.
**Validity**: compiles.
