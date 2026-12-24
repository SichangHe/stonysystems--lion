crate: lion-executor
# M90 — all workers have the interrupt of worker 0

**Target**: `Seat::for_all`, which makes the table of all workers of a runtime.
**Mutation**: give each worker's context the interrupt of worker 0.
**Liveness violation**: a wake does not end the sleep of the other workers, so it waits for up to 100 ms.
**Predicted catch**: none: Verus accepts it. `lion/tests/wakes_end_sleeps.rs` fails.
**Validity**: compiles.
