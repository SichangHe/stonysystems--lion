crate: lion-executor
# M45 — only Verus sees that a task goes back into the queue

**Target**: the call of `requeue` in `Turn::end_poll`.
**Mutation**: `#[cfg(verus_keep_ghost)]` before it, so that Verus reads the call and the compiler does not.
**Violation**: a task that yields is never polled again. `tests/yields.rs` in lion-utility hangs.
**Predicted catch**: not by Verus, which accepts it, but by `tools/check_source.py`, which `ci.sh` runs first.
**Validity**: compiles.
