crate: lion-reactor
# M47 — `clear` takes the bit of a new event away

**Target**: the loop in `Readiness::clear`.
**Mutation**: do not give up when the word counts a new event.
**Violation**: the event is lost, and the task that waits for it sleeps for ever. By reading; no test was run on it.
**Predicted catch**: `Word::clear` (`readiness/word.rs`) requires that the word still has the count of `seen`.
**Validity**: compiles.
