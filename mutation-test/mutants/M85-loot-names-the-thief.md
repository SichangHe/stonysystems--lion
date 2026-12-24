crate: lion-executor
# M85 — the log names the wrong victim

**Target**: `Locked::steal_first` (`src/types/queues/steal.rs`).
**Mutation**: write the number of the thief into the receipt, where that of the victim belongs.
**Liveness violation**: none at once, but the thief's log says that it stole from itself, and the theorem builds on these logs.
**Predicted catch**: `Receipt::new`: the log with the `StolenBy` is not that of the thief.
**Validity**: compiles.
