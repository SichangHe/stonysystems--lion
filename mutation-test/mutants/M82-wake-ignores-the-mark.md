crate: lion-executor
# M82 — a wake queues a task that is still on its way

**Target**: `WokenQueue::wake`, for a task that this worker stole but has not put into its queue yet.
**Mutation**: ignore the mark `MOVING`.
**Liveness violation**: the task has no entry in this queue yet, so the wake changes flags that it may not touch.
**Predicted catch**: nothing shows that the queue has an entry for the task.
**Validity**: compiles. `steal_tests.rs` in lion-executor has a wake between the two holds of a steal.
