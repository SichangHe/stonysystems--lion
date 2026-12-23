crate: lion-executor
# M07 — the drain swallows wakeups

**Target**: `accept` in `types/queues.rs`, which `take_woken` and `take_shared` call for each drained task.
**Mutation**: delete `self.push_back(turn, live);` (the log still records honestly).
**Liveness violation**: woken tasks are taken out of the wake queue but never enqueued —
wakeups are lost; the drain→FIFO link is severed.
**Predicted catch**: accept's ensures
`final(self)@ == old(self)@.push(r@)`.
**Validity**: compiles; stress must hang.
