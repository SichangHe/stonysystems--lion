crate: lion-executor
# M08 — a new task is accepted but never queued

**Target**: `Locked::push_new` in `types/queues.rs`.
**Mutation**: delete the `push_back`.
**Liveness violation**: a spawned task is never polled, though the log says that it joined.
**Predicted catch**: the mutex's invariant: the real queue holds what the ghost queue does.
**Validity**: compiles.
