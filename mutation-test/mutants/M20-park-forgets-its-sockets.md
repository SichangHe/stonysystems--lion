crate: lion-reactor
# M20 — `park` replaces its `Registrations` by new ones

**Target**: `Reactor::park`, before `free_released`.
**Mutation**: poll a new epoll instance, which knows no socket.
**Violation**: no socket that was registered before ever reports an event.
**Predicted catch**: `park` ensures that `registrations.sources()` stays the same.
**Validity**: compiles.
