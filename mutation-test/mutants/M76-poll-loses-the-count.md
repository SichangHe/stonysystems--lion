crate: lion-executor
# M76 — the start of a poll loses the count of references

**Target**: `LiveTasks::poll` in `types/task.rs`.
**Mutation**: swap the word for `RUNNING`, as was right while the flags had a byte of their own.
**Violation**: the count is 0 while references exist, so the next one given back wraps it, or frees the task under the others.
**Predicted catch**: the invariant of the word (`WordInv`): its count is that of the references.
**Validity**: compiles; the tests of lion-utility must fail.
