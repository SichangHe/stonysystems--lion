crate: lion-executor
# M77 — the end of the last poll loses the count of references

**Target**: `Turn::finish` in `types/task.rs`.
**Mutation**: store `DONE` instead of setting it.
**Violation**: as M76.
**Predicted catch**: as M76.
**Validity**: compiles; the tests of lion-utility must fail.
