crate: lion-executor
# C1 (control, trusted region) — spawned tasks are never taken

**Target**: the body of `try_recv_raw` in `ext.rs` (inside #[verifier::external_body]).
It was `take_task_ready_from_tls` when the experiment ran; all wakes are verified now, also
those from other threads.
**Mutation**: return `None`.
**Liveness violation**: no spawned task ever starts — a real and fatal liveness bug.
**Prediction**: **SURVIVED** (verify stays green) — the function's ensures make
zero claims; the mutation sits inside the declared trust boundary. On the model
side the injection schedule covers delivery, and that assumption is now false of the real
system. Stress must hang.
