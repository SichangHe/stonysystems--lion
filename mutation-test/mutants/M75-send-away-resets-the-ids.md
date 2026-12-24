crate: lion-utility
# M75 — who sends all away resets the IDs

**Target**: `Queue::send_away` in `sync/queue.rs`.
**Mutation**: if the line is empty then, the next ID is 0.
**Violation**: as in M70.
**Predicted catch**: `send_away`, which leaves `next_id` as it is.
**Validity**: compiles.
