crate: lion-executor
# M09 — polls something other than the head of the queue

**Target**: `Locked::pop_front` in `types/queues.rs`, which picks the task that `poll_loop` polls.
**Mutation**: `pop_back` on the `VecDeque`: the newest task first.
**Liveness violation**: the oldest task starves while others keep joining, so
`fifo_task_selection` is broken.
**Predicted catch**: the ensures of `pop_front`, that the first entry of the queue came out.
**Validity**: compiles.
