crate: lion-executor
# M68 — every new task is refused

**Target**: `WokenQueue::push_new` in `types/queues.rs`.
**Mutation**: it gives each new task back as if the executor were gone.
**Violation**: no spawned task ever runs.
**Predicted catch**: `Locked::gone`: only the step that closes the queue makes the token that shows it.
**Validity**: compiles.
