crate: lion-executor
# M61 — a poll that never polls

**Target**: `LiveTasks::poll` in `types/task.rs`.
**Mutation**: it reports `Pending` and never calls the future.
**Violation**: no task ever runs, but the log has its polls.
**Predicted catch**: `LiveTasks::poll` promises a receipt of this task and this turn (`Polled`), and there is none to give.
**Validity**: compiles.
