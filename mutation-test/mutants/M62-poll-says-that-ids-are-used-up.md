crate: lion-utility
# M62 — a poll says that there are no more IDs

**Target**: `State::poll` in `sync/semaphore.rs`.
**Mutation**: instead of joining the line it returns `UsedUp`.
**Violation**: whoever would have to wait panics.
**Predicted catch**: `polled`, which allows `UsedUp` only if the queue `is_used_up`.
**Validity**: compiles.
