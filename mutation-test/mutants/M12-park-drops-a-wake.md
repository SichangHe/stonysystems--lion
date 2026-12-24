crate: lion-executor
# M12 — of the wakes of other threads, only the first is used

**Outdated**: the code that this mutant changes is gone since the global queue.

**Target**: the loop in `take_cross_thread_wakes`.
**Mutation**: stop after the first wake.
**Liveness violation**: the second wake is out of the channel already, and is lost. The
rest stay in the channel until the next time.
**Predicted catch**: the loop's `ensures next is None`, and so `SleepToken::take_wakes`.
**Validity**: compiles.
