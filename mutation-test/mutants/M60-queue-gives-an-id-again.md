crate: lion-utility
# M60 — the queue gives an ID again

**Target**: `Queue::park` in `sync/queue.rs`.
**Mutation**: the ID is one more than that of the last in the line, or 0 if the line is empty.
**Violation**: one that `notify_waiters` sent away, and that did not look yet, has the same ID as the next that comes. When it looks, it takes that one out of the line, and the next `notify_one` wakes nobody. `tests/cancel.rs` catches it too.
**Predicted catch**: `park`, which gives `next_id`.
**Validity**: compiles.
