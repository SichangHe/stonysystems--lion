crate: lion-reactor
# M44 — `Reactor::set_waker` forgets the waker

**Target**: the body of `Reactor::set_waker`.
**Mutation**: return no old wakers, and do nothing else.
**Violation**: a task that waits for a socket of its own reactor is never woken.
**Predicted catch**: `set_waker` ensures that the log got the two entries of `SetWaker`, with this waker.
**Validity**: compiles.
