crate: lion-executor
# M91 — a worker sleeps without a look at the others

**Target**: `Executor::park`.
**Mutation**: leave out `sees_loot`, the look at the queues of all other workers before the sleep.
**Liveness violation**: a task that waits behind a busy worker is stolen up to 100 ms later.
**Predicted catch**: none: Verus accepts it. `a_worker_sees_what_it_would_steal` in `steal_tests.rs` fails.
**Validity**: compiles.
