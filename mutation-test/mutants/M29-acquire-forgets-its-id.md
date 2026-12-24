crate: lion-utility
# M29 — an `Acquire` forgets its ID

**Target**: `Acquire::step` in `sync/semaphore.rs`.
**Mutation**: it does not keep the ID that it got in the line.
**Violation**: each poll joins the line again. What the old places are served is lost for ever.
**Predicted catch**: `Acquire::step` promises to keep the ID (`has_in_line`).
**Validity**: compiles.
