crate: lion-executor
# M09 — polls something other than the FIFO head

**Target**: `pop_current` in `next_task.rs`, which picks the task that `poll_loop` polls.
**Mutation**: put the head task at the back and take the next one. (A poll now needs
the `Turn` that only the queue gives, so an invented ID does not compile.).
**Liveness violation**: the head task starves — FIFO fairness (which
fifo_task_selection depends on) is broken.
**Predicted catch**: `queue[0] == id` and the `is_fifo_head_at` ensures of `pop_current`.
**Validity**: compiles.
