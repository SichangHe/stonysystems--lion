crate: lion-utility
# M26 — permits come back and nobody is woken

**Target**: `Semaphore::give_back` in `sync/semaphore.rs`.
**Mutation**: it drops the wakers of who was served, and assumes that some states, made up, are as it promises.
**Violation**: a waiter has its permits but is never polled again.
**Predicted catch**: `Semaphore::give_back` needs a step that its lock has seen (`Lock::has_changed`).
**Validity**: compiles.
