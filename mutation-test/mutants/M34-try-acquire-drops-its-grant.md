crate: lion-utility
# M34 — `try_acquire` drops its grant

**Target**: `Permit::try_new` in `sync/semaphore.rs`.
**Mutation**: it takes more than one permit, drops them, and says that there are none.
**Violation**: these permits are lost for ever.
**Predicted catch**: `Permit::try_new` fails only if the lock was held and no permit taken (`has_refused`).
**Validity**: compiles.
