crate: lion-executor
# M81 — a wake uses the queue of the former owner

**Target**: `WokenQueue::wake`, which looks at the task's word again once it has the lock.
**Mutation**: do not go on to the new owner's queue if the word names another worker.
**Liveness violation**: the flags belong to the other worker's lock, and the task lands in a queue of a worker that does not have it.
**Predicted catch**: the wake is not used up in this case, and the entry of the task is not known to be in this queue.
**Validity**: compiles. `steal_tests.rs` in lion-executor has a wake for a task that was stolen since.
