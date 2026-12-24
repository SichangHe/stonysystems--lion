crate: lion-executor
# M07 — the drain swallows wakeups

**Outdated**: the code that this mutant changes is gone since the global queue.

**Target**: `drain_deferred_into_local` in `ext.rs`, which moves the tasks that yielded into the
local queue. (The drains of the wake queues, which the experiment mutated, are gone.)
**Mutation**: delete `turn.requeue(..);` (the log still records honestly).
**Liveness violation**: a task that yields is taken out of the deferred queue but never
enqueued, so it never runs again.
**Predicted catch**: the loop invariant that no turn is open (`self.turn` is empty): a turn that
is dropped keeps its ticket there.
**Validity**: compiles; stress must hang.
