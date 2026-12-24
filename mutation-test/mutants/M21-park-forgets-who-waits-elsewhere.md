crate: lion-reactor
# M21 — `park` forgets the waker that was set on another thread

**Target**: the loop of `Reactor::process_io_events`.
**Mutation**: do not call the second waker that `mark_ready` returns.
**Violation**: a task on another thread that waits for the socket sleeps forever.
**Predicted catch**: `io_event_ready_action` requires a `Called` for the waker in `Marked`.
**Validity**: compiles.
