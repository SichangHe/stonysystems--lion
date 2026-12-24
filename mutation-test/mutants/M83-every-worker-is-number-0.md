crate: lion-executor
# M83 — every worker gets the number 0

**Target**: `Seat::for_all`, which makes the table of all workers of a runtime.
**Mutation**: tell each worker's context that its number is 0.
**Liveness violation**: new tasks name worker 0 as their owner, so wakes go to its queue, which does not have them.
**Predicted catch**: the invariant of `Table`: number i gives worker i.
**Validity**: compiles.
