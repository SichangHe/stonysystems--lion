crate: lion-executor
# M06 — next_task reports no task despite a nonempty queue

**Target**: `next_task`.
**Mutation**: return None at function entry.
**Liveness violation**: ready tasks are never selected.
**Predicted catch**: ensures `old(self).queue().len() > 0 ==> ret is Some`.
**Validity**: compiles.
