crate: lion-utility
# M30 — a dropped permit is forgotten

**Target**: `Permit::give_back` in `sync/semaphore.rs`.
**Mutation**: it calls `forget`, so the semaphore has fewer permits from then on.
**Violation**: some day no permit is left, and all who wait do so for ever.
**Predicted catch**: `Permit::give_back` promises that its permits came back (`has_got_back`).
**Validity**: compiles.
