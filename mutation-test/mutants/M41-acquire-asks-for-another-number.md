crate: lion-utility
# M41 — an `Acquire` asks for another number

**Target**: `Acquire::new` in `sync/semaphore.rs`.
**Mutation**: it asks for one permit instead of `n`.
**Violation**: the caller works with fewer permits than it asked for.
**Predicted catch**: `is_new`.
**Validity**: compiles.
