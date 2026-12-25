crate: lion-executor
# M06 — next_task reports no task despite a nonempty queue

**Target**: in `next_task`, the first `self.pop_current()`.
**Mutation**: discard the popped value and fall through to the None path (or
return None at function entry).
**Liveness violation**: ready tasks are never selected (and the discard variant
makes a task vanish outright).
**Predicted catch**: ensures `has_live_entry(..) ==> result.is_some()`;
the discard variant additionally breaks the invariant of the queue.
**Validity**: compiles.
