crate: lion-slab
# M56 — a slot that no vector has makes a trusted promise impossible

**Target**: `Slab::remove`.
**Mutation**: `ensure_slot(u64::MAX)` first. That promised that the slot is there, so Verus accepted `assert(false)` after it.
**Violation**: in a release build all entries are dropped. No crate uses lion-slab today.
**Predicted catch**: `ensure_slot` requires a slot below `usize::MAX`.
**Validity**: compiles.
