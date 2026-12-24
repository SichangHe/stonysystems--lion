crate: lion-executor
# M85 — the log names the wrong victim

**Target**: `Locked::steal_first` (`src/types/queues/steal.rs`).
**Mutation**: write the number of the thief into the loot, where that of the victim belongs.
**Liveness violation**: none at once, but the thief's log says that it stole from itself, and the theorem builds on these logs.
**Predicted catch**: `Loot::fits`: the victim is not the thief.
**Validity**: compiles.
