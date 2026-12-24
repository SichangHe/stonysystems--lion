crate: lion-executor
# M07 — a task that yields is not queued again

**Target**: `end_poll` in `types/task.rs`, which queues a task that was woken during its poll. That is also
how a task yields. (The drains, which the experiment mutated, are gone.)
**Mutation**: delete `queue.requeue(..);`.
**Liveness violation**: a task that yields, or is woken during its poll, never runs again.
**Predicted catch**: the ensures that no turn is open: the ticket is still in `turn`.
**Validity**: compiles; stress must hang.
