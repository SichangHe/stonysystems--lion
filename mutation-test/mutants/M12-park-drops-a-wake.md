crate: lion-executor
# M12 — whoever wins a wake forgets to queue the task

**Target**: `TaskRef::wake_by_ref` in `types/task.rs`. (The loop over the wakes of other threads, which
this mutant changed at first, is gone.)
**Mutation**: return after `set_queued`, without `push_woken`.
**Liveness violation**: the task counts as queued, so later wakes do nothing, and it never runs again.
**Predicted catch**: only a task that joined gives the proof `WakeNoted`; a winner gets none from
`set_queued`.
**Validity**: compiles; stress must hang.
