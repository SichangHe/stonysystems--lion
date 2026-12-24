crate: lion-executor
# M11 — a park logs without the look that ends a sleep

**Target**: `look_after_sleep` in `park`.
**Mutation**: call `look` instead, which ends no sleep.
**Violation**: only of the proof, as both calls do nothing at run time: nothing shows that the
look came after the sleep, so tasks that woke in it could be missing from the log.
**Predicted catch**: `inv` after the park (`is_awake`).
**Validity**: compiles.
