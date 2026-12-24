crate: lion-utility
# M37 — an `Acquire` drops its grant and says that there are no more IDs

**Target**: `Acquire::step` in `sync/semaphore.rs`.
**Mutation**: it drops a grant of more than one permit, and returns `None`.
**Violation**: these permits are lost for ever, and the task panics.
**Predicted catch**: `None` only if the poll said `UsedUp`.
**Validity**: compiles.
