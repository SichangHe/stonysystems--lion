crate: lion-executor
# M88 — a thief takes tasks from the back

**Target**: `Locked::steal_first` (`src/types/queues/steal.rs`).
**Mutation**: take the last task out of the queue instead of the first.
**Liveness violation**: those at the front may wait for ever.
**Predicted catch**: the queue and its proof state must have the same order.
**Validity**: compiles.
