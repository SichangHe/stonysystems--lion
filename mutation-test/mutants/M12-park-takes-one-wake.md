crate: lion-executor
# M12 — only one wake of another thread is taken at a time

**Target**: the loop in `take_cross_thread_wakes`.
**Mutation**: stop after the first wake.
**Violation**: the other wakes of a sleep are named in a later entry than its `Park`, and
their tasks wait longer.
**Predicted catch**: `last is None` in `SleepToken::take_wakes`.
**Validity**: compiles.
