crate: lion-reactor
# M43 — every timer fires at the first `park`

**Target**: the time that `Reactor::park` gives to `wake_expired_timers`.
**Mutation**: the end of all time in place of the time that was read.
**Violation**: every sleep and timeout ends at once. `a_sleep_never_ends_early` (lion-utility, `tests/time.rs`) fails.
**Predicted catch**: `wake_expired_timers` requires the time of the last look at the clock in the log, and `park` ensures
that only the timers that are due by then are gone (`due_are_gone`).
**Validity**: compiles.
