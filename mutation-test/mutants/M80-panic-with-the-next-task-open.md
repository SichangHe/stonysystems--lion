crate: lion-executor
# M80 — after a panic the next task is taken out and forgotten

**Target**: `next_task`, which ends a poll and takes the next task in one hold.
**Mutation**: take the next task also if the poll panicked.
**Liveness violation**: `continue_panic` does not return, so the task that was taken out is never polled nor put back.
**Predicted catch**: `continue_panic` requires `inv`, which says that no poll is open.
**Validity**: compiles.
