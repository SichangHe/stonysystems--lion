crate: lion-utility
# M36 — a merge that fails forgets permits

**Target**: `Permit::try_merge` in `sync/semaphore.rs`.
**Mutation**: what is too much is forgotten instead of given back.
**Violation**: the semaphore has fewer permits from then on.
**Predicted catch**: `Permit::try_merge` says that it gave them back (`has_got_back`).
**Validity**: compiles.
