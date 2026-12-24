crate: lion-executor
# M62 — the receipt of another task's poll

**Target**: `LiveTasks::poll` in `types/task.rs`.
**Mutation**: it polls one task twice, saves a receipt, and shows it for the next task, which it does not poll.
**Violation**: that task is not polled, but the log has its poll.
**Predicted catch**: `LiveTasks::poll` promises a receipt of this task and this turn (`Polled`).
**Validity**: compiles.
