crate: lion-executor
# M100 — a wake tries the old owner again and again

**Target**: `TaskRef::wake_by_ref`, after the task was stolen between its look at the word and the lock.
**Mutation**: do not take over the word that names the new owner.
**Liveness violation**: the wake never returns, unless the task comes back. The task is not woken, and the thread that wakes it is lost.
**Predicted catch**: none: Verus accepts it, as this loop is not proven to end. The test `a_wake_that_comes_too_late_goes_to_the_new_owner` in `steal_tests.rs` fails after 20 s.
**Validity**: compiles, with a warning.
