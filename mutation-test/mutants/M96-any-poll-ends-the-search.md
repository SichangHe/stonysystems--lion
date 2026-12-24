crate: lion-executor
# M96 — a worker that found nothing passes the search on

**Target**: `with_task_context` (`src/types/waker.rs`).
**Mutation**: call `before_poll` there, so also for `block_on`'s future, which is polled after each tick.
**Violation**: a worker that was woken and finds no task wakes the next one, and so on for ever. A runtime without tasks uses one core.
**Predicted catch**: none: Verus accepts it. `workers_without_tasks_sleep` in `lion/tests/idle.rs` fails.
**Validity**: compiles.
