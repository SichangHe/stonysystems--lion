crate: lion-executor
# M96 — a woken worker wakes the next one, though no task waits

**Target**: `look` (`src/crew.rs`).
**Mutation**: wake one whatever the look saw.
**Violation**: workers wake each other in vain.
**Predicted catch**: none: Verus accepts it. `no_task_no_wake` in `crew.rs` fails. `an_own_wake_that_tells_nobody_is_made_up_for`
in `lion/tests/wakes_end_sleeps.rs` mostly fails, too.
**Validity**: compiles.
