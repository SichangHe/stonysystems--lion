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

**After the run**: the code has changed since, and only the patches follow it. C1 and M05–M09
were fitted to the new executor (Verus still catches M05–M09 and passes C1). M10 is deleted:
the ledger it broke is gone. M11 and M12 are new. M07 now loses yields, since the drains of the wake queues are gone,
and M08 is in `LiveTasks::insert`. results/ and RESULTS.md show the original run. Two mutants are
milder now: M09 takes the second task and puts the head last, which only breaks the order, and
C1 loses only wakes from other threads. Both pass stress; under C1,
`lion-utility/tests/task_alloc.rs::wakes_from_other_threads_arrive` hangs. M05–M08, with the new M07
and M08, hang stress 3 times out of 3.

**Since the global queue and the atomic bits**: the patches C1, M05–M09, M11 and M12 no longer apply,
and nobody has fitted them yet. M07 (the drain of yields) and M12 (the loop over wakes of other
threads) aim at code that is gone; C1 aims at the plain channel, which now carries a claim about
its log. C2, C3 and M01–M04 still apply.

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
