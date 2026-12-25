crate: lion-executor
# M12 — whoever wins a wake forgets to queue the task

**Target**: `WokenQueue::wake` in `types/queues.rs`. (The loop over the wakes of other threads, which
this mutant changed at first, is gone.)
**Mutation**: return once the flags say `Queued`, without `push`.
**Liveness violation**: the task counts as queued, so later wakes do nothing, and it never runs again.
**Predicted catch**: only a task that joined gives the proof `WakeNoted`; whoever finds the task idle gets none.
**Validity**: compiles; stress must hang.
