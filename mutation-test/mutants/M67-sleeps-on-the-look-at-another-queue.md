crate: lion-executor
# M67 — the worker sleeps on the look at another queue

**Target**: `Executor::park_action` in `executor/ext.rs`.
**Mutation**: if there is work, it makes a second `WakeCtx`, looks at that empty queue, and sleeps in its own reactor with that token.
**Violation**: tasks in the queue wait up to 100 ms, and wakes do not end the sleep.
**Predicted catch**: `park_raw` asks for the sleep token of this worker's queue.
**Validity**: compiles.
