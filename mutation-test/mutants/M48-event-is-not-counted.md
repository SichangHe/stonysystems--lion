crate: lion-reactor
# M48 — an event is not counted

**Target**: `Readiness::note_event`.
**Mutation**: set the bits only.
**Violation**: a `clear` that looked before the event takes its bit away, and the task sleeps for ever.
**Predicted catch**: `Word::set_of_event` needs the proof that `Word::count` gives (`readiness/word.rs`).
**Validity**: compiles. One test of lion-reactor fails.
