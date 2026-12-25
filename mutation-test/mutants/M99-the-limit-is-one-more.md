crate: lion-executor
# M99 — one task more than the limit may wait

**Target**: `Member::has_task` (`src/crew.rs`).
**Mutation**: count one task less.
**Violation**: with `wake_limit` 0, a task beside a long poll waits up to 100 ms, though another worker sleeps.
**Predicted catch**: none: Verus accepts it. `a_limit_lets_sleepers_sleep` in `crew.rs` and `wakes_end_sleeps.rs` fail.
**Validity**: compiles.
