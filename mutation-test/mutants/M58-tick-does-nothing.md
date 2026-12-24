crate: lion-executor
# M58 — a tick that does nothing

**Target**: `Executor::tick` in `executor/tick.rs`.
**Mutation**: it returns at once.
**Violation**: no task is ever polled.
**Predicted catch**: `Executor::tick` promises `executor_progress`: the log grows by one whole tick.
**Validity**: compiles.
