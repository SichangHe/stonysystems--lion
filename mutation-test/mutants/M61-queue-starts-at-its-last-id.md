crate: lion-utility
# M61 — a new queue has one ID left

**Target**: `Queue::new` in `sync/queue.rs`.
**Mutation**: `next_id` starts at `u64::MAX - 1`.
**Violation**: the second wait panics, as there are no more IDs.
**Predicted catch**: `new`, which starts at 0.
**Validity**: compiles.
