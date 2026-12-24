crate: lion-executor
# M86 — all but the first stolen task are lost

**Target**: `Locked::put_stolen` (`src/types/queues/steal.rs`).
**Mutation**: do not put them into the queue.
**Liveness violation**: they are in the live task list and count as queued, so no wake queues them.
**Predicted catch**: the queue and its proof state must have the same tasks.
**Validity**: compiles.
