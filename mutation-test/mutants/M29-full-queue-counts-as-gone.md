crate: lion-executor
# M29 — a queue with a task in it counts as closed

**Target**: `WokenQueue::push_woken` in `types/queues.rs`.
**Mutation**: if a task waits in the queue already, a woken task is dropped as if the executor were gone.
**Violation**: the task is never polled again.
**Predicted catch**: `Locked::gone`: only the step that closes the queue makes the token that shows it.
**Validity**: compiles.
