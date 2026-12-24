crate: lion-executor
# M59 — a tick that only sleeps

**Target**: `Executor::tick` in `executor/tick.rs`.
**Mutation**: it looks at the queue and parks, but never polls and never says in the log that a tick began or ended.
**Violation**: no task is ever polled.
**Predicted catch**: `Executor::tick` promises `executor_progress`: the log grows by one whole tick.
**Validity**: compiles. Without that promise, Verus accepts it.
