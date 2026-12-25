crate: lion-executor
# M08 — an injected task is accepted but never enrolled

**Target**: `pop_injection_action` in `ext.rs`.
**Mutation**: delete `self.local_queue.push_back(turn, ..);` (variant M08b:
delete the slab insert as well).
**Liveness violation**: a spawned task is popped off the injection queue and
then never queued — it is never polled.
**Predicted catch**: the invariant after the injection (the log's
PopInjection{Some} grows the spec queue while the real queue does not).
**Validity**: compiles.
