crate: lion-executor
# C1 (control, trusted region) — wakes of other threads are never taken

**Target**: the body of `take_cross_thread_wakes` in `ext.rs`
(inside #[verifier::external_body]). It was `take_task_ready_from_tls` when
the experiment ran; wakes on the executor's own thread are verified now.
**Mutation**: delete the loop.
**Liveness violation**: all wakes from other threads are lost — a real and
fatal liveness bug.
**Prediction**: **SURVIVED** (verify stays green) — the function's ensures make
zero claims; the mutation sits inside the declared trust boundary. On the model
side the taskwake_arrival_within assumption covers delivery, and that
assumption is now false of the real system. Stress passes now;
`wakes_from_other_threads_arrive` in lion-utility must hang.
