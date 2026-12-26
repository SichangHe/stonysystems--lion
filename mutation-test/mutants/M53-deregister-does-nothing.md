crate: lion-reactor
# M53 — `deregister_io_resource` does nothing

**Target**: the body of `Reactor::deregister_io_resource`.
**Mutation**: say that it worked, and do nothing.
**Violation**: the OS keeps the socket's entry until it is closed, and its memory and wakers are never freed.
**Predicted catch**: it ensures that the socket is gone (`sources`), and which three entries the log got.
**Validity**: compiles.
