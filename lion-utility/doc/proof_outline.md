# lion-utility Proof Outline

> A concise account of **what each lion-utility utility proves**, where the trust
> boundary sits, and the **call contract** the glue has with the verified kernels.
> It does not cover concrete proof steps.

## In one sentence

lion-utility uses an **IronFleet-style** structure: each utility = a **verified
pure state-machine kernel** + **whole-module trusted glue**. The kernel uses
executable Verus (exec fn + proof) to enclose **the protocol decisions and the
state machine** inside the verification boundary, and maintains inductive
invariants on the ghost state; the glue (whole-file
`#![cfg_attr(verus_keep_ghost, verus::trusted)]`, plain Rust invisible to Verus)
(a) honestly feeds real-world observations (syscall results, readiness, the real
waker identity) into the kernel; (b) carries out the external effects the kernel
decides on (register / set_waker / wake); and (c) holds
real-world bookkeeping of its own — waker maps, park episodes, delivery loops,
and cancellation (`Drop`) paths. The glue consumes every kernel decision
mechanically, and the conventions the verifier cannot check are guarded by
regression tests (`tests/cancel.rs`, `tests/decisions.rs`).

## §0 Legitimate trust base (explicitly retained, not provable inside Verus)

- Real syscall results: mio's read/write, readiness (`is_readable`/`is_writable`).
- Real `Waker::wake()` semantics, and the identity mapping between `WakerView=int`
  and the real `Waker`.
- The `Pin`/`Context` plumbing, and std primitives such as `Arc`/`std::sync::Mutex`/`UnsafeCell`.
- The glue modules as a whole: they are plain Rust outside `verus!{}`, so the
  kernel call protocol (right step, right order, `requires` upheld) is a convention, checked by
  regression tests rather than the verifier.

Unlike reactor/executor (whose trust is per-function `external_body` edges),
lion-utility's trust is module-granular. What IS verified: the state machines,
their inductive invariants, data semantics, and the protocol decisions — the
kernels decide, and the glue consumes those decisions mechanically.

## Reused templates

`lion-utility-spec`'s `framework/{action_safety, async_contract, module_spec}` +
`generic/{events, log, invariants, contract, extension}`, isomorphic to
lion-liveness.

- `ActionSafety{acceptance, validity}` — `∀i: acceptance(l,i) ⟹ validity(l,i)`.
- `AsyncContract{acceptance, fulfillment, assumption}` (no `arrival` field since
  the S1 framework unification) + `bounded_liveness_env_without_arrival` (the
  env form; the non-env form is not used in this crate).
- `utility_inv(l) = wakeup_guarantee(l) ∧ resource_ownership(l)` (the two general safety invariants).

---

## 1. Wakeup-side kernels

### SleepKernel (`time/sleep/`)
- State: deadline + the ghost log of registered timers.
- Invariant: `utility_inv` (wakeup goes through the **timer** branch; resource_ownership tracks the timer rid).
- Trust boundary: the real clock / reactor registration; liveness is delegated to the reactor's `bounded_timer_wakeup`.

### IoKernel (`net/tcp/`)
- State: resource_id + armed + ghost log.
- Invariant: `utility_inv` (wakeup goes through the **io** branch; resource_ownership tracks the io rid).
- `poll_step(m, was_ready, would_block)` decides `Arm | Complete`, with `(a is Arm) <==> (!was_ready || would_block)`.
- Trust boundary: mio syscall / readiness / set_waker; liveness is delegated to the reactor's `bounded_io_wakeup`.

---

## 2. Combinator kernels

### TimeoutKernel (`time/timeout_kernel.rs`)
- `poll_step(fut_ready, sleep_ready)` decides. Theorem: **`Pending ⟺ !fut_ready ∧ !sleep_ready`** — timeout is Pending only when both sub-futures are Pending, so every Pending carries a wakeup source (the wrapped future's own, or the already-verified Sleep's timer). Compositionally well-formed.

### IntervalKernel (`time/interval_kernel.rs`)
- State: `deadline`/`period` + ghost `first`/`fires`.
- Theorem: **`deadline == first + fires×period`**, strictly +period every tick (monotonic, no drift).

---

## 3. Trust-boundary overview (per trusted-glue file)

Every glue module is trusted as a whole file (`verus::trusted`, plain Rust
invisible to Verus). Glue is not decision-free: it contains waker maps, park
bookkeeping and delivery loops; it consumes every kernel decision mechanically
and carries the cancellation (`Drop`) paths — all guarded by regression tests
(`tests/cancel.rs`, `tests/decisions.rs`):

| glue file | trusted (within §0) | call contract to the kernel |
|---|---|---|
| `time/sleep/future.rs` | Pin/Context, reactor registration | drives SleepKernel.poll_step |
| `net/tcp/{stream,listener,socket}.rs`, `net/addr.rs` | mio syscall/readiness, real waker, UnsafeCell (into_split) | IoKernel.poll_step/new/drop_step |
| `time/timeout.rs` | Pin/Box, sub-future poll | TimeoutKernel.poll_step |
| `time/interval.rs` | real Instant, Sleep | IntervalKernel.tick_step |
| `fs/mod.rs` | all of std::fs (runtime-independent, trusted wholesale) | no kernel (pure blocking-IO wrapper) |

> The correspondence of the real `Waker` and `WakerView=int` is part of the trust base.
>
> `lion_utility::sync` is Tokio's. Nothing is proven of it here.

## Completion status

`./verify.sh` (counts: `EXPECTED_OUTPUT.md`): 0 errors / 0 assume / 0 admit.
