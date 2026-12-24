crate: lion-executor
# M65 — a new queue has the token of a closed one, and refuses tasks

**Target**: `QueueParts::new` and `Locked::gone` in `types/queues.rs`, and `push_new`.
**Mutation**: the token is made while the queue is new, and each new task is refused. From a review.
**Violation**: no spawned task ever runs.
**Predicted catch**: the token of a closed queue needs that the executor is over (`closed_means_over`), and a new queue is not (`QueueParts::new`).
**Validity**: compiles.
