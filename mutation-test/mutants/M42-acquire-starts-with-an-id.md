crate: lion-utility
# M42 — an `Acquire` starts with an ID

**Target**: `Acquire::new` in `sync/semaphore.rs`.
**Mutation**: it starts with the ID 0, as if it were in the line.
**Violation**: it takes the permits of another waiter, or hears that the semaphore is closed.
**Predicted catch**: `is_new`.
**Validity**: compiles.
