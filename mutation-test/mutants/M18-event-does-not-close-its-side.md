crate: lion-reactor
# M18 — an event does not note that the other side sends no more

**Target**: the bits that `SocketRecord::mark_ready` sets.
**Mutation**: treat a side that is closed as only ready.
**Violation**: no event comes after that one. Once a read has cleared the bit, the task that reads sleeps forever.
**Predicted catch**: `Marked::new` needs all bits of the event, and the event is logged only with a `Marked`.
**Validity**: compiles.
