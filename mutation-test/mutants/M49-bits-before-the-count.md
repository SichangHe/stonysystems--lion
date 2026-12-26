crate: lion-reactor
# M49 — the bits of an event are set before it is counted

**Target**: `Readiness::note_event`.
**Mutation**: the two steps in the other order.
**Violation**: a `clear` between the two takes the new bit away, and the task sleeps for ever.
**Predicted catch**: `Word::set_of_event` needs the proof that `Word::count` gives (`readiness/word.rs`).
**Validity**: compiles. **No test notices it.**
