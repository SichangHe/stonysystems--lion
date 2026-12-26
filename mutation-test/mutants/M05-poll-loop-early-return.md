crate: lion-executor
# M05 — a whole cycle exits without polling any task

**Target**: `lion-executor/src/executor/tick.rs`, `poll_loop` entry.
**Mutation**: unconditional `return;` at the top (before the
loop).
**Liveness violation**: runnable tasks sit in the queue while the tick polls
nothing — scheduling stalls; the FIFO→poll link is severed.
**Predicted catch**: poll_loop's ensures
`*final(count) == event_interval || finds_empty_between(..)`.
**Validity**: compiles; stress must hang (additional runtime check).
