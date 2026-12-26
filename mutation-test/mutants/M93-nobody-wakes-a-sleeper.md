crate: lion-executor
# M93 — a task of a busy worker wakes nobody

**Target**: `WakeCtx::tell` (`src/types/waker.rs`).
**Mutation**: leave out the call of `Member::has_task`.
**Liveness violation**: the task waits up to 100 ms for a thief.
**Predicted catch**: none: Verus accepts it. `sleepers_come_for_the_tasks_of_a_busy_worker` in `lion/tests/wakes_end_sleeps.rs` fails.
**Validity**: compiles.
