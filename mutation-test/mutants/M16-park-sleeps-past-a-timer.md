crate: lion-reactor
# M16 — `park` sleeps past the first timer

**Target**: the wait of the poll in `Reactor::park`.
**Mutation**: wait as long as was asked, whatever the timers say.
**Violation**: a sleep of 1 ms ends after up to 100 ms.
**Predicted catch**: `waits_no_longer` in what `park` ensures.
**Validity**: compiles.
