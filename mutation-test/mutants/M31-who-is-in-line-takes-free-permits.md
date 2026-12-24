crate: lion-utility
# M31 — who is in line takes free permits

**Target**: `Semaphore::poll` in `sync/semaphore.rs`.
**Mutation**: who is in line already may take free permits, as `try_acquire` does.
**Violation**: its place in line stays, and what that is served is lost for ever.
**Predicted catch**: `Semaphore::poll` may tell only what a poll with the same ID came to (`may_say`).
**Validity**: compiles.
