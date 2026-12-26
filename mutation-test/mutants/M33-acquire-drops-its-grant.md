crate: lion-utility
# M33 — an `Acquire` drops its grant

**Target**: `Acquire::step` in `sync/semaphore.rs`.
**Mutation**: it drops a grant of more than one permit, and returns an error.
**Violation**: these permits are lost for ever.
**Predicted catch**: `Acquire::step` returns an error only if the poll said `Closed`.
**Validity**: compiles.
