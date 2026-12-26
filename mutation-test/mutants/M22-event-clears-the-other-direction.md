crate: lion-reactor
# M22 — an event takes the readiness of the other direction away

**Target**: `SocketRecord::mark_ready`.
**Mutation**: after the bits of the event are set, clear the bit of the other direction.
**Violation**: the OS does not report that direction again, so a task that wants to write sleeps forever.
**Predicted catch**: `Readiness::clear` requires `os_has_no_more`, which verified code cannot show.
**Validity**: compiles.
