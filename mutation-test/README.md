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
   nonzero exit = CAUGHT. Record the FIRST failing invariant/contract (a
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
the job today, as their text says: C1 loses all that joins the queue, M07 loses tasks that yield, M08 new tasks, M12
all other woken ones, and M09 polls the newest task first. Verus catches M05–M09, M11 and M12, and passes C1. Under
stress, C1, M05–M08 and M12 hang 3 times out of 3. M09, which only breaks the order, and M11, which changes only
the proof, pass.

M13 is new too. A review found that Verus accepted it; since `OneWake`, Verus rejects it. The test `queue_from_threads` in lion-utility hangs on it.

M14 came with the flag that says that the worker sleeps. Verus rejects it.

M15 to M18 came with the proof of what a `park` must have done. Verus accepted all four before, and rejects them now.
A review then found M19 and M20, which that proof still accepted. Verus rejects them since `park` promises more.
M21 came with the second place for a waker, for sockets that wait on another thread. Verus rejects it.
A second review found M22 and M23. Verus rejects them since the bits are in a module of their own (`readiness.rs`).

M24 and M25 are in the semaphore. Verus accepted both before, and rejects them since the semaphore says who leaves its line, and
returns a receipt for the wakers that it called. A review found M26, which a first version of that receipt would have accepted.

An attack on the proofs found M27 to M30. Verus accepted all four before. It rejects M27 and M28 since `Executor::tick` promises
one whole tick, and M29 and M30 since only a closed queue says that its executor is gone. Verus still accepts four others that we know of:
a push that never unlocks the queue, one that locks it twice, a park that never runs the reactor, and a spawn that drops the
task and reports success (see TCB_and_limitations.md).

M61 to M64 are polls that did not happen: none at all, the receipt of another task's poll, the receipt of an earlier poll, and a
poll that returns before its end. Verus accepted the first and the last before. It rejects all four since `Executor::tick` returns a
receipt for each poll that it logs. M65 and M66 come from a review: they make the token of a closed queue while the queue is new,
and then refuse each new task or drop each woken one. Verus accepted both until that token said that the executor is over.

M67 also comes from an attack: the worker sleeps with tasks in its queue, on the look at another, empty queue. Verus accepted it
before `park_raw` asked whose sleep token it gets.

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
