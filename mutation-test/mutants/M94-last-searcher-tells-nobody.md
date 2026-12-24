crate: lion-executor
# M94 — the last worker that searches wakes no other

**Target**: `Member::end_search` (`src/crew.rs`).
**Mutation**: leave out the call of `wake_one`.
**Liveness violation**: senders left tasks to that worker. It finds one, and the others wait up to 100 ms.
**Predicted catch**: none: Verus accepts it. `sleepers_come_for_the_tasks_of_a_busy_worker` in `lion/tests/wakes_end_sleeps.rs` fails.
**Validity**: compiles.
