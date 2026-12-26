crate: lion-reactor
# M52 — the loop that wakes the timers never ends, and its end is assumed

**Target**: the loop in `Reactor::wake_expired_timers`.
**Mutation**: as M46, but with `assume_termination`.
**Violation**: the first `park` never returns.
**Predicted catch**: not by Verus, which accepts it, but by `tools/check_source.py`, which `ci.sh` runs first.
**Validity**: compiles.
