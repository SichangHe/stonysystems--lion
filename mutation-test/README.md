# mutation-test — proof-sensitivity experiment

**Purpose**: measure how tightly the proof structure constrains the
implementation by checking whether the verifier REJECTS liveness-breaking
mutants — answering "could a wrong implementation verify just as well?".
Trusted-region control mutants additionally map the declared TCB boundary
empirically.

**Status**: EXECUTED (adjudicated results in results/; see RESULTS.md and
results/matrix.md). Supplemental run: the correctness-stress column
was extended from the M04/M05/M07/C1/C3 validity sample to ALL mutants via
`./stress-all.sh` (results/stress-matrix.md, raw in results/stress-runs.jsonl;
analysis in results/matrix.md). Headline addition: the whole timer-fire link
(M01–M04) PASSES stress while the verifier rejects it — the executor-side
mutants (M05–M10) all hang 3/3.

**Mutant provenance**: the mutant list was designed by a large language model
(prompted to break one link of the fire→drain→FIFO→poll liveness chain per
mutant), then human-reviewed and locked before execution.

## Protocol (locked before execution; no mid-run changes)

1. **Locked list**: 10 verified-region mutants (M01–M10, laid out along the
   fire→drain→FIFO→poll liveness chain) + 3 trusted-region controls (C1–C3)
   under mutants/. During execution only anchor-text drift may be fixed;
   mutants must not be replaced.
2. **Catch criterion**: run `./verify.sh` for the mutated crate; any error /
   nonzero exit = CAUGHT. (Later addition: or `tools/check_source.py` refuses it.) Record the FIRST failing invariant/contract (a
   column of the traceability matrix).
3. **Validity (both required)**: each mutant must (a) pass plain
   `cargo build` (otherwise it exercises the type system, not the verifier);
   (b) genuinely break liveness. For M04, M05, M07, C1, C3 additionally run
   correctness-stress and expect a hang ("this bug hangs real workloads, and
   the verifier rejects it statically").
4. **Disposition rules (declared up front)**:
   - A verified-region mutant that SURVIVES (verify stays green) is a major
     finding — an invariant gap. Record it, fix the invariant, keep the
     mutant in the report. Never silently drop it.
   - A control that is CAUGHT is also a finding (the trusted boundary is
     smaller than declared). Record it as such.
5. **One mutant at a time**: apply → build → verify → record → revert
   (git checkout). No stacking.

**After the run**: the code has changed since, and only the patches follow it; results/ and RESULTS.md show the
original run. C1, M05–M09, M11 and M12 fit the executor with one queue behind a mutex. M10 is deleted: the ledger
it broke is gone. M11 and M12 are new. Some mutants keep their number but aim at the code that does
the job today, as their text says: C1 does not run the task that it polls, M07 loses tasks that yield, M08 all that join, M12
those that are woken while idle, and M09 polls the newest task first. Verus catches M05–M09, M11 and M12, and passes C1. Under
stress, C1, M05–M08 and M12 hang 3 times out of 3. M09, which only breaks the order, and M11, which changes only
the proof, pass.

M80 came when one hold began to end a poll and to take the next task. Verus rejects it.

M81 and M82 came when a task's word began to name its owner, M83 with the table of all workers. Verus rejects all three.

M84 to M88 and M92 came with the steal. Verus rejects them. M89 and M90 are what no proof shows, so Verus accepts them, and only a test catches them: M89 a wake that finds the mark
and returns without the lock (`a_wake_between_the_holds_comes_before_the_poll` under Miri), M90 workers with one and the same interrupt
(`lion/tests/wakes_end_sleeps.rs`). So does M91, a worker that sleeps without a look at the queues of the others (`steal_tests.rs`). M93 is a fault in
who wakes a sleeper for the task of a busy worker (`src/crew.rs`), of which nothing is proven (`sleepers_come_for_the_tasks_of_a_busy_worker`).
M94 to M98 leave out other parts of its rules, and M99 counts wrongly for `wake_limit`. Tests in `crew.rs` and `steal_tests.rs` catch them. Verus accepts M100, too, a wake that
tries the old owner of a stolen task again and again, as that loop is not proven to end: `a_wake_that_comes_too_late_goes_to_the_new_owner` catches it. `lion/tests/idle.rs` tests that workers without tasks sleep.

M13 is new too. A review found that Verus accepted it; since `OneWake`, Verus rejects it. The test `queue_from_threads` in lion-utility hangs on it.

M14 came with the flag that says that the worker sleeps. Verus rejects it.

M15 to M18 came with the proof of what a `park` must have done. Verus accepted all four before, and rejects them now.
A review then found M19 and M20, which that proof still accepted. Verus rejects them since `park` promises more.
M21 came with the second place for a waker, for sockets that wait on another thread. Verus rejects it.
A second review found M22 and M23. Verus rejects them since the bits are in a module of their own (`readiness.rs`).

M24 and M25 are in the semaphore. Verus accepted both before, and rejects them since the semaphore says who leaves its line, and
returns a receipt for the wakers that it called. A review found M26, which a first version of that receipt would have accepted.

M27 is in the semaphore too. Verus accepted it before, and rejects it since each step says what it does to the stock of permits.
M28 came with the proof that everyone in line is served some day (`sync/served.rs`). Verus rejects it.
A review of that proof found M29 and M30. Verus rejects them since `Acquire::step` and `Permit::give_back` promise more.
A second review found M31 to M36: permits that get lost after the lock was left. Verus rejects them since each function on the way to the caller says what the lock saw.
A third found M37 to M42, where such a contract was missing or too weak.
An attack on the proofs found M70 to M73, which Verus accepted: which ID the queue gives, where it starts, when a poll may say that there are no more, and when
permits may not be added. M74 and M75 bring M70 back by another way. Verus rejects them since the queue says which ID is next, and since these errors say why.
(M58 to M69 are not used.)

An attack on the reactor's proof found M43 and M44. Verus rejects them since `park` and `set_waker` promise more.
M47 is of the same attack. Verus rejects it since `readiness/word.rs` says in which steps the word may change.
A review found M48 to M51, which it still accepted. Verus rejects M48 to M50 since only `Word` makes the proof that an event was counted and its bits set, and
M51 since `park` says that it deregisters nothing. Its second round found M57: `Word::set_of_event` now uses the proof up.
An attack on all of Lion found M53 to M56. Verus rejects M53 and M54 since the reactor's functions say what they log, and M55 and M56 since five trusted functions
of the timer wheel and the slab require more. They need no `assert(false)`: it only shows that Verus believed anything there.
Verus accepts M45, M46 and M52, and always will: `tools/check_source.py`, which `ci.sh` and `run.sh` run first, rejects them.

## Expected output

Traceability matrix:
| mutant | liveness-violation mechanism | result | catching invariant/contract | runtime behavior |
Target headline: 10/10 CAUGHT + 3/3 SURVIVED (controls). Any deviation is a
more valuable finding, handled per rule 4.

## Running

```
./run.sh            # all mutants: apply/verify/revert each, emit RESULTS.md
./run.sh M03        # single mutant
```
Patch files are generated at execution time from the specs in mutants/*.md
(if the source has drifted, the function/semantic anchors in the spec are
authoritative).
