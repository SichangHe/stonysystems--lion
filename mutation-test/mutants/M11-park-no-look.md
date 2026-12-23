crate: lion-executor
# M11 — a park logs without the look that ends a sleep

**Target**: `look_after_sleep` in `park`.
**Mutation**: call `look` instead, which ends no sleep.
**Violation**: nothing shows that the look came after the sleep, so the `Park` entry may
lack tasks that woke in it. This one breaks only the log's accuracy.
**Predicted catch**: `inv` after the park (`is_awake`).
**Validity**: compiles.
