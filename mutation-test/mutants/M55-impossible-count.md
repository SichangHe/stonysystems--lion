crate: lion-timer-wheel
# M55 — a full count makes a trusted promise impossible

**Target**: `TimerWheel::wheel_insert_inner`.
**Mutation**: set the level's count to `u64::MAX` before `slot_push`. That promised one more, which cannot be, so Verus accepted `assert(false)` after it, and
the loss of the timer.
**Violation**: a timer that moves to a lower level is lost.
**Predicted catch**: `slot_push` requires true counts, and one that is not full.
**Validity**: compiles.
