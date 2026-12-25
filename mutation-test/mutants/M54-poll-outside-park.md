crate: lion-reactor
# M54 — `register_timer` polls, and throws the events away

**Target**: `Reactor::register_timer`.
**Mutation**: poll first, with an honest entry in the log, and drop what came.
**Violation**: the OS does not send these events again, so tasks sleep for ever. Three tests of `sockets.rs` in lion-utility fail.
**Predicted catch**: every function of the reactor but `park` ensures `polls_nothing`.
**Validity**: compiles.
