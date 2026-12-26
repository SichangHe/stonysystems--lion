crate: lion-executor
# C1 (control, trusted region) — a poll does not run the task

**Target**: `poll_future` in `types/task_raw.rs`
(inside #[verifier::external_body]). It was `take_task_ready_from_tls` when
the experiment ran, and then our wrapper of `VecDeque`. Neither exists any more.
**Mutation**: say that the task waits, without running it.
**Liveness violation**: no task ever makes progress — a real and
fatal liveness bug.
**Prediction**: **SURVIVED** (verify stays green) — the function's ensures are
trusted; the mutation sits inside the declared trust boundary. Stress must hang.
