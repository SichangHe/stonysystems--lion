crate: lion-reactor
# M46 — the loop that wakes the timers never ends

**Target**: the loop in `Reactor::wake_expired_timers`.
**Mutation**: go on when no timer is due, with `exec_allows_no_decreases_clause` in place of `decreases`.
**Violation**: the first `park` never returns.
**Predicted catch**: not by Verus, which accepts it, but by `tools/check_source.py`, which `ci.sh` runs first.
**Validity**: compiles.
