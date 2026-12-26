crate: lion-executor
# M97 — a worker steals more than once after a look

**Target**: `Executor::steal` (`src/executor/steal.rs`).
**Mutation**: keep the right to steal.
**Violation**: the second theft has no mark, so nobody hears of what it brought: up to 100 ms.
**Predicted catch**: none: Verus accepts it. `a_worker_steals_once_after_each_look` in `steal_tests.rs` fails.
**Validity**: compiles.
