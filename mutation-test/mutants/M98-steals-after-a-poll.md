crate: lion-executor
# M98 — a worker steals though it polled a task since its look

**Target**: `Executor::next_turn` (`src/executor/steal.rs`).
**Mutation**: keep the right to steal over a poll.
**Violation**: that poll took the mark away, so nobody hears of what the theft brought: up to 100 ms.
**Predicted catch**: none: Verus accepts it. `a_poll_ends_the_right_to_steal` in `steal_tests.rs` fails.
**Validity**: compiles.
