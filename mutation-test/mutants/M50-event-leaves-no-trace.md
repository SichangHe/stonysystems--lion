crate: lion-reactor
# M50 — an event is neither counted nor set

**Target**: `Readiness::note_event`.
**Mutation**: do nothing.
**Violation**: the task that waits for the event asks the OS in vain, or not at all.
**Predicted catch**: only `Word::set_of_event` makes a `BitsSet` (`readiness/word.rs`).
**Validity**: compiles. Five tests of lion-reactor fail.
