crate: lion-utility
# M25 — the semaphore wakes nobody

**Target**: `wake` in `sync/semaphore.rs`.
**Mutation**: it drops the wakers of who was served.
**Violation**: a waiter has its permits but is never polled again.
**Predicted catch**: `wake` must return a `Called` for these wakers, which only calling them gives.
**Validity**: compiles.
