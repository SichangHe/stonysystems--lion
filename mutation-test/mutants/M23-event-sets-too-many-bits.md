crate: lion-reactor
# M23 — an event marks its socket as closed

**Target**: the bits that `SocketRecord::mark_ready` sets.
**Mutation**: also set the bits that say that both sides are closed.
**Violation**: the socket looks ready for good, so tasks ask the OS again and again.
**Predicted catch**: `Marked::new` requires exactly the bits of the event.
**Validity**: compiles.
