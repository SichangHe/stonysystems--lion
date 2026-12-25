crate: lion-executor
# M07 — the drain swallows wakeups

**Target**: `take_woken` in `types/queues.rs`, which each `drain` calls.
**Mutation**: delete `self.push_back(turn, live);` (the log still records honestly).
**Liveness violation**: woken tasks are taken out of the wake queue but never enqueued —
wakeups are lost; the drain→FIFO link is severed.
**Predicted catch**: take_woken's ensures
`final(self)@ == old(self)@.push(r@)`.
**Validity**: compiles; stress must hang.
