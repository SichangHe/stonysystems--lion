crate: lion-utility
# M24 — a waiter that leaves takes the next one along

**Target**: `State::leave` in `sync/semaphore.rs`.
**Mutation**: it also has the queue forget the waiter with the next ID.
**Violation**: that waiter is never woken, or its permits are lost.
**Predicted catch**: `State::leave` promises that nobody else leaves the line (`left`).
**Validity**: compiles.
