crate: lion-executor
# M95 — a sender takes a worker out of the list, and does not end its sleep

**Target**: `Member::has_task` (`src/crew.rs`).
**Mutation**: no wake if it is the worker of the task, as the sender ended its sleep before.
**Violation**: if the sender was slow, that worker sleeps again, and is in no list: nobody wakes it for the tasks of others.
**Predicted catch**: none: Verus accepts it. `a_late_word_of_a_task_ends_the_next_sleep` in `crew.rs` hangs.
**Validity**: compiles.
