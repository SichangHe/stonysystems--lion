crate: lion-utility
# M28 — `try_acquire` goes before the line

**Target**: `State::try_take` in `sync/semaphore.rs`.
**Mutation**: it takes free permits also if others wait.
**Violation**: one who waits for many permits waits for ever, as others take them one by one.
**Predicted catch**: `State::try_take` says that nobody waits when it gives permits; `took` in `sync/served.rs` needs it.
**Validity**: compiles.
