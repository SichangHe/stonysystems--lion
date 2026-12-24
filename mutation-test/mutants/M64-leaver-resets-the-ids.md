crate: lion-utility
# M64 — the last to leave resets the IDs

**Target**: `Queue::leave` in `sync/queue.rs`.
**Mutation**: if the line is empty then, the next ID is 0.
**Violation**: as in M60: one that was sent away, but did not look, may have the ID of a new one. `tests/cancel.rs` catches it too.
**Predicted catch**: `leave`, which leaves `next_id` as it is.
**Validity**: compiles.
