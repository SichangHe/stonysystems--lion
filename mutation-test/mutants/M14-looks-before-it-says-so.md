crate: lion-executor
# M14 — the worker looks at the queue before it says that it will sleep

**Target**: the last look in `Executor::park`.
**Mutation**: look at the queue first, and call `will_sleep` afterwards.
**Violation**: a task that joins between the two ends no sleep, as its thread sees that the worker is
awake. The task waits for up to 100 ms.
**Predicted catch**: `park_action`, which requires a look after `will_sleep` before the worker may wait.
**Validity**: compiles. Runs of `lion-utility/tests/sleep_and_wake.rs` seldom see it, as the two steps are
nanoseconds apart. `lion-reactor/tests/interrupt.rs` finds the same fault in its own copy of these steps, under Miri.
