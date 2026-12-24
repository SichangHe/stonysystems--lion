crate: lion-executor
# C1 (control, trusted region) — nothing gets into the queue

**Target**: `VecDeque::push_back` in `collections/vec_deque.rs`
(inside #[verifier::external_body]). It was `take_task_ready_from_tls` when
the experiment ran; how a woken task gets into the queue is verified now, down to this call.
**Mutation**: forget the value instead of adding it.
**Liveness violation**: no task is ever polled — a real and
fatal liveness bug.
**Prediction**: **SURVIVED** (verify stays green) — the function's ensures are
trusted; the mutation sits inside the declared trust boundary. Stress must hang.
