crate: lion-executor
# M08 — an injected task is accepted but never enrolled

**Target**: `LiveTasks::insert` in `types/task.rs`, which `pop_injection_action` calls.
**Mutation**: delete `self.admit(task, ..);`, which queues the new task.
**Liveness violation**: a spawned task is popped off the injection queue and
then never queued — it is never polled.
**Predicted catch**: insert's ensures that the new task joined the queue
(`history.last() == r@`).
**Validity**: compiles.
