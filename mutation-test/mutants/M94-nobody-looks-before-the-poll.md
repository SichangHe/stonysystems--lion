crate: lion-executor
# M94 — a woken worker or a thief does not look into the queues

**Target**: `before_poll` (`src/crew.rs`).
**Mutation**: never look.
**Violation**: if it has a task of its own, or brought several, nobody hears of the others. They wait up to 100 ms.
**Predicted catch**: none: Verus accepts it. `a_task_does_not_wait_for_one_that_has_its_own` in `crew.rs` and `a_thief_wakes_one_for_the_rest_that_it_brought` in `steal_tests.rs` fail.
**Validity**: compiles.
