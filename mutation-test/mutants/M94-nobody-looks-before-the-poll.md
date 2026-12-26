crate: lion-executor
# M94 — a woken worker or a thief does not look into the queues

**Target**: `before_poll` (`src/crew.rs`).
**Mutation**: never look.
**Violation**: if a thief brought several tasks while the last idle worker looked, nobody hears of the others. They wait up to 100 ms.
**Predicted catch**: none: Verus accepts it. `a_thief_wakes_one_for_the_rest_that_it_brought` in `steal_tests.rs` fails.
**Validity**: compiles.
