crate: lion-reactor
# M15 — `park` skips the events that carry an error

**Target**: the loop of `Reactor::process_io_events`.
**Mutation**: go on with the next event if this one has `error` set.
**Violation**: the OS does not send the event again, so a task that waits for the socket sleeps forever.
**Predicted catch**: `handled` of the log must grow by all events of the poll. Verus accepted this
fault before `park` had to show that.
**Validity**: compiles.
