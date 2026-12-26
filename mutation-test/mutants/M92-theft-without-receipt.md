crate: lion-executor
# M92 — a theft enters the thief's log without its receipt

**Target**: `Locked::put_stolen` (`src/types/queues/steal.rs`).
**Mutation**: throw the receipt away. The entry itself stays right.
**Liveness violation**: none by itself. But then nothing says that the victim's log has the same steal, and the theorem builds on that.
**Predicted catch**: `QueueLogInv`: each `StolenFrom` in the log has a receipt.
**Validity**: compiles.
