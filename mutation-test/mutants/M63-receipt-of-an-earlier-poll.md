crate: lion-executor
# M63 — the receipt of an earlier poll

**Target**: `LiveTasks::poll` in `types/task.rs`.
**Mutation**: after a poll it begins another turn without a poll and shows the receipt of the turn before.
**Violation**: the wakes that came during the poll are forgotten, so the task may wait for ever.
**Predicted catch**: `LiveTasks::poll` promises a receipt of this task and this turn (`Polled`).
**Validity**: compiles.
