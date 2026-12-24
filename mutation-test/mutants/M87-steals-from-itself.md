crate: lion-executor
# M87 — a worker steals from itself

**Target**: `WorkerRef::other` (`src/types/table.rs`).
**Mutation**: give out a worker's own context, too.
**Liveness violation**: none at once, but the worker takes its own lock twice in turn for nothing, and its log says that it was robbed by itself.
**Predicted catch**: the promise of `other`.
**Validity**: compiles.
