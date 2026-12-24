crate: lion-utility
# M39 — a forgotten permit comes back

**Target**: `Permit::forget` in `sync/semaphore.rs`.
**Mutation**: it gives its permits back.
**Violation**: more run at once than the user wanted.
**Predicted catch**: `Permit::forget` says that a step left the line and the free permits alone (`has_looked`).
**Validity**: compiles.
