crate: lion-executor
# M07 — a task that yields is not queued again

**Target**: `Locked::end_poll` in `types/queues.rs`, which queues a task that was woken during its poll. That is also
how a task yields. (The drains, which the experiment mutated, are gone.)
**Mutation**: delete `self.push(..);`.
**Liveness violation**: a task that yields, or is woken during its poll, never runs again.
**Predicted catch**: the invariant of the lock: a task whose flags say `Queued` is in the queue.
**Validity**: compiles; stress must hang.
