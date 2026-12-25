crate: lion-utility
# M35 — `split` loses permits

**Target**: `Permit::split` in `sync/semaphore.rs`.
**Mutation**: it takes out more than one permit, drops them, and returns `None`.
**Violation**: these permits are lost for ever.
**Predicted catch**: with `None`, `Permit::split` leaves as many as before.
**Validity**: compiles.
