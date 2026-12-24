crate: lion-reactor
# M51 — `park` deregisters a due timer in place of waking it

**Target**: `Reactor::wake_expired_timers`.
**Mutation**: log that the timer is deregistered, and drop its waker. Some lemmas lose the condition that `park` deregisters
nothing; they still hold. A trusted stand-in gives the timer's ID to running code, which has it only as ghost.
**Violation**: the task that sleeps is never woken.
**Predicted catch**: `is_one_park` says that `park` logs no such entry.
**Validity**: made by a reviewer; not run.
