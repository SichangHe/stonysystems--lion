crate: lion-reactor
# M19 — the panic of a timer's waker goes on before the events are handled

**Target**: `Reactor::park`, before `process_io_events`.
**Mutation**: also call `resume_waker_panic` there.
**Violation**: the events of this poll are lost, and the OS does not send them again.
**Predicted catch**: `resume_waker_panic` requires `is_one_park`.
**Validity**: compiles.
