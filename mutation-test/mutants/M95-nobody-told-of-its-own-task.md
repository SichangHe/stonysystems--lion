crate: lion-executor
# M95 — a sleeper is woken to steal, and nobody notes that it has a task of its own

**Target**: `Crew::wake_one` (`src/crew.rs`).
**Mutation**: do not leave the mark if the chosen one counts as busy already.
**Liveness violation**: it takes its own task first, and tells nobody of the other one. That one waits up to 100 ms while others sleep.
**Predicted catch**: none: Verus accepts it. `a_task_does_not_wait_for_one_that_has_its_own` in `crew.rs` fails, and mostly
`two_wakes_of_one_sleeper_wake_two` and `a_wake_and_a_spawn_by_a_busy_worker_wake_two` in `lion/tests/wakes_end_sleeps.rs`.
**Validity**: compiles.
