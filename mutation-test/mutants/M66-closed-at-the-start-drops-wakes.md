crate: lion-executor
# M66 — a new queue has the token of a closed one, and drops wakes

**Target**: `QueueParts::new` and `Locked::gone` in `types/queues.rs`, and `push_woken`.
**Mutation**: the token is made while the queue is new, and each woken task is dropped. From a review.
**Violation**: a woken task is never polled again.
**Predicted catch**: the token of a closed queue needs that the executor is over (`closed_means_over`), and a new queue is not (`QueueParts::new`).
**Validity**: compiles.
