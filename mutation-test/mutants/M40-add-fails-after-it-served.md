crate: lion-utility
# M40 — `try_add` fails after it served

**Target**: `Semaphore::try_add` in `sync/semaphore.rs`.
**Mutation**: it adds permits and serves waiters, drops their wakers, and returns an error.
**Violation**: who was served is never polled again.
**Predicted catch**: an error only if a step left the line and the free permits alone (`has_looked`).
**Validity**: compiles.
