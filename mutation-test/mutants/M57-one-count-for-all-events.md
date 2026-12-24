crate: lion-reactor
# M57 — one count serves every event

**Target**: `Readiness::note_event`.
**Mutation**: `Readiness::new` counts once and keeps the proof; `note_event` shows it for each event and counts none.
**Violation**: a `clear` that looked before the event takes its bit away, and the task sleeps for ever.
**Predicted catch**: `Word::set_of_event` uses the proof up, and `Counted` cannot be copied. A kept proof can only be lent, which Verus refuses.
**Validity**: compiles without Verus. One test of lion-reactor fails.
