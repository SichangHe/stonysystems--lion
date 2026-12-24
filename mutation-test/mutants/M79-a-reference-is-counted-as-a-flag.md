crate: lion-executor
# M79 (control, trusted) — a new reference is counted in the flags

**Target**: `count_new_ref` in `types/task_raw.rs`, the one trusted step on the word.
**Mutation**: add 1 instead of `ONE_REF`.
**Violation**: the clone sets or carries flags, and the count misses a reference: a use after free.
**Predicted catch**: none by Verus, which believes the contract. The tests of lion-utility must fail.
**Validity**: compiles.
