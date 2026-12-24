crate: lion-reactor
# M17 — `park` does not free released sockets

**Target**: `Registrations::free_released` in `Reactor::park`.
**Mutation**: do not call it.
**Violation**: the memory and the wakers of each closed socket stay as long as the reactor.
**Predicted catch**: `poll_events_action` requires `has_freed`.
**Validity**: compiles.
