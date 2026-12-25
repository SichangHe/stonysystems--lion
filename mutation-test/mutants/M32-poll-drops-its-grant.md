crate: lion-utility
# M32 — a poll drops its grant

**Target**: `Semaphore::poll_waiting` in `sync/semaphore.rs`.
**Mutation**: it drops a grant of more than one permit, and says that the semaphore is closed.
**Violation**: these permits are lost for ever.
**Predicted catch**: it may say `Closed` only if a poll came to that, or if it gave a wrong grant back (`may_say`).
**Validity**: compiles.
