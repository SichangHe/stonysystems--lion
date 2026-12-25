crate: lion-executor
# M13 — whoever wins a wake looks at the flags again, and forgets to queue the task

**Target**: `WokenQueue::wake` in `types/queues.rs`.
**Mutation**: after the flags are set, look at them again, and return as they say `Queued`.
**Liveness violation**: as M12.
**Predicted catch**: that look needs a `OneWake`, and the first one has used it up.
**Validity**: compiles; `lion-utility/tests/queue_from_threads.rs` must hang.
