# Invariants and how `tick()` is verified

> What the executor's invariants are, WHERE each is defined, and how they relate to the
> verification of the `tick()` API. The short version: there are **two distinct kinds** of
> invariant, `park`/`poll_task`/… carry only the first kind, and the log-only `executor_inv`
> (the `fifo_task_selection` family) is established one level up — at `tick()` — as a
> **preservation** proof. See also [proof_outline.md](./proof_outline.md).

## Two kinds of invariant — do not conflate them

### (1) Coupling invariants — log ↔ runtime data structures

These tie the ghost `log@` to the concrete executor state (the local queue, `task_slab@`):

| Invariant | Definition | Meaning |
|---|---|---|
| `queue_ok(queue)` | `src/executor/inv.rs` | the local queue, as the executor last saw it, matches, one by one, the FIFO of ghost IDs derived from `l`; every entry is live and there is one per task |
| `all_queue_tids_injected(l, queue)` | `src/proof/invariants.rs:301` | every tid in the local queue was popped from injection |
| `slab_matches_log(slab, l)` | `src/proof/invariants.rs:308` | the live tasks (`live_tasks`: `task_slab` under ghost IDs) match what the log records |
| `task_slab.wf()` | `src/types/task.rs` (`LiveTasks`) | the live set holds the owner token of each of its tasks, at the index the task knows |

**Every exec sub-function carries these in its `requires`/`ensures`**: `park`, `poll_task`,
`pop_injection`, `next_task`, `drain_deferred_into_local`, `tick`
(`src/executor/{ext,park,poll_task,next_task,tick}.rs`). They are threaded step by
step so the concrete state and the ghost log never drift apart.

Five facts about each task hold between any two steps of any thread. They live in the tokens
of `TaskSm` and in each task's own invariant (`src/types/task_state.rs`), not in `Executor::inv`, so that they need not change
when a ticket moves to another worker:

- a woken or running, unfinished task has exactly one ticket;
- one of its executor's queues answers for that ticket, so dropping it does not verify
  (`LocalInv`, with `WokenInv` for the queues);
- a task that was woken during its poll does not go idle afterwards (`use_up_ticket`), and
  every wake shows that it took effect (`WakeNoted`);
- the count equals the references held, and the last one frees the task;
- a held reference keeps the address from being reused.

### The local queue can grow while a task runs

A wake on the executor's thread puts its task into the local queue at once, also during
`poll_future` or the park, when the executor cannot log it. `QueueSm` (`src/types/queues.rs`)
keeps a ghost history of all tasks that ever joined and a count of those taken out:

- `now`, in the queue's own invariant, is the true state. Anyone on the thread may append a
  task to it.
- `seen`, held by the executor, is what it last saw. Taking a task out needs this token, so
  nobody else can. What the executor saw is therefore always a prefix of the real history.

Each time the executor looks (`WokenQueue::look`, `pop_front`), it logs the tasks that joined
since: in `joined` of `PollTask` or `Park`, in the IDs of `Drain{Deferred}`, or, when it takes a
task or starts a tick outside of these, in an entry `Wakes{joined}`, which it writes only if
there are any. After a poll the logged queue is `drop_n(queue, consumed) + joined`.

A sleep must show in the log at once. The executor owns a token (`SleepToken`) for this. `park_action`,
the only sleep, puts it to `Asleep`. `take_cross_thread_wakes` moves it on when the channel gives nothing
more, and `look_after_sleep` back to `Awake`, with one more sleep counted. `Executor::inv` demands `Awake`,
and as many counted sleeps as there are `Park` entries. So a park that does not look, looks or logs late,
or calls `park_action` twice for one entry does not verify (see also mutants M11 and M12).

Tasks that wake each other keep this queue full, so the executor takes the wakes of other threads
not only when it is empty, but also every `POLLS_PER_LOOK` polls (`tick.rs`). Otherwise such a wake
waits until the tick ends, 128 polls. No proof covers that bound; `tests/local_queue.rs` does.

The coupling invariants are bundled in `Executor::inv` (`src/executor/inv.rs`).

**This is why `park`'s signature shows `inv`
but NOT `executor_inv` / `fifo_task_selection`** — those are the *other* kind, below.

### (2) `executor_inv` — log-only invariants (the `fifo_task_selection` family)

Pure properties of `l` alone (no reference to the queue or `task_slab`). The `inv_X` and `eq_X` are in
`src/proof/invariants.rs`, the `X()` in `lion-executor-spec/src/invariants/`, each in **two forms plus a bridge**:

- `inv_X(l)` — the direct predicate (e.g. `inv_fifo_task_selection`, `:99`);
- `X()` — the framework struct (`fifo_task_selection() -> ActionSafety<Log>`;
  or `tick_polls_if_runnable() -> LocalLiveness<Log>`);
- `eq_X` — proves `action_safety_satisfied(X(), l) <==> inv_X(l)` (e.g. `eq_fifo_task_selection`).

Aggregated (`src/proof/invariants.rs:121`): `executor_inv(l) = structural_inv(l) && semantic_inv(l)`, **7 conjuncts**:

- `structural_inv` (3): `tick_has_park`, `tick_has_pop_injection`, `tick_has_drain_deferred`
  (action-safety);
- `semantic_inv` (4): `tick_polls_if_runnable` (local-liveness), `poll_within_tick`,
  `valid_task_polling`, `fifo_task_selection` (action-safety).

## How `executor_inv` reaches the `tick()` API

`executor_inv` is **not** carried by the sub-functions. It is established one level up:

1. **Per-conjunct preservation lemmas** (`src/proof/preservation.rs`): one proof fn per conjunct —
   `fifo_task_selection_preserved` (`:263`), `tick_has_park_preserved` (`:42`),
   `poll_within_tick_preserved` (`:150`), `valid_task_polling_preserved` (`:187`),
   `tick_polls_if_runnable_preserved` (`:219`), `tick_has_pop_injection_preserved` and
   `tick_has_drain_deferred_preserved`. Each proves its conjunct holds on
   `new_log` given `executor_inv(old_log)` + the **structural facts** a well-formed tick segment
   provides.

2. **Aggregators** (`preservation.rs`): `structural_inv_preserved` (`:290`),
   `semantic_inv_preserved` (`:316`), and `executor_inv_preserved` (`:362`) —
   `executor_inv(old_log) ==> executor_inv(new_log)` for a well-formed tick segment.

3. **`tick()`** (`src/executor/tick.rs:296`):
   ```
   requires executor_inv(old(self).log@) && <coupling invariants>
   ensures  executor_inv(self.log@)      && <coupling invariants>
   ```
   Its body runs `park` / `pop_injection` / `poll_task` / the drain (which establish the log
   STRUCTURE + coupling), then calls `executor_inv_preserved` to turn that structure into
   `executor_inv(self.log@)`.

So `fifo_task_selection` (and the rest of `executor_inv`) **is genuinely proven** — inside
`fifo_task_selection_preserved` / `executor_inv_preserved`, and surfaced as a `tick()`
postcondition. The sub-functions only supply the raw material (structure + coupling).

## Scope / trust boundary (important, honest)

`executor_inv` is verified as a **preservation** (inductive step), NOT as an always-holding
runtime fact:

- **`tick()` PRESERVES it** (`executor_inv(old) ==> executor_inv(new)`) — this inductive step is
  genuinely proven, over single-state (satisfiable) invariants.
- **The base case is NOT established in verified code**: `Reactor`/executor construction —
  `Executor::new` (`src/executor/new.rs`) — does **not** `ensures executor_inv(self.log@)` (it
  just sets `log = empty`). `executor_inv(empty)` is in fact true (the ∀-over-indices are
  vacuous on the empty log), but that is not wired.
- **The driver is trusted**: the real drive loop `block_on` (`src/lib.rs`, the `loop { … exec.tick() }`)
  sits **outside `verus!`**, so `tick()`'s `requires executor_inv(…)` is never discharged by a
  verified caller.

Net: "the executor **maintains** `fifo_task_selection` (and the rest of `executor_inv`)" is a
**proven preservation**; "the **running** executor **always satisfies** it from startup" relies
on the **trusted** base case (`new`) and the **trusted** (un-verified) driver loop. When
`lion-liveness` consumes `executor_inv`, it consumes this preservation guarantee (its own
parallel spec copy of the same invariants), not a fully-grounded runtime theorem.
