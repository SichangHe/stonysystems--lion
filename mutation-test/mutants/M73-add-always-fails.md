crate: lion-utility
# M73 — permits can never be added

**Target**: `State::add` in `sync/semaphore.rs`.
**Mutation**: it always returns `Err`.
**Violation**: `add_permits` always panics.
**Predicted catch**: `add`, which fails only if there would be more than `MAX_PERMITS`.
**Validity**: compiles.
