crate: lion-executor
# M13 — whoever wins a wake looks at the flags again, and forgets to queue the task

**Target**: `TaskRef::wake_by_ref` in `types/task.rs`.
**Mutation**: after `set_queued`, look at the flags again, and return as the task counts as woken.
**Liveness violation**: as M12.
**Predicted catch**: that look needs a `OneWake`, and winning the wake has used it up.
**Validity**: compiles; `lion-utility/tests/queue_from_threads.rs` must hang.
