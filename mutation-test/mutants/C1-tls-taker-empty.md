crate: lion-executor
# C1 (control, trusted region) — wakes of other threads are never sent

**Target**: the body of `WakeCtx::send` in `waker.rs`
(inside #[verifier::external_body]). It was `take_task_ready_from_tls` when
the experiment ran; wakes on the executor's own thread are verified now, and so is
the loop that takes those of others.
**Mutation**: delete the send.
**Liveness violation**: all wakes from other threads are lost — a real and
fatal liveness bug.
**Prediction**: **SURVIVED** (verify stays green) — the function's ensures are
trusted; the mutation sits inside the declared trust boundary. On the model
side the task_wake_queued_within assumption covers delivery, and that
assumption is now false of the real system. Stress passes now;
`wakes_from_other_threads_arrive` in lion-utility must hang.
