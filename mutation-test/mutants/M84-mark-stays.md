crate: lion-executor
# M84 — a stolen task keeps its mark

**Target**: `Locked::enlist` (`src/types/queues/steal.rs`), which puts a stolen task into the thief's list.
**Mutation**: leave the mark `MOVING` in its word.
**Liveness violation**: each later wake finds the mark and does nothing, so the task is never polled again.
**Predicted catch**: the word must say what the task's place says.
**Validity**: compiles.
