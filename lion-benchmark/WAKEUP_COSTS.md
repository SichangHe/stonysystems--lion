# Where Lion spends more CPU than Tokio: three cases
(authored by agents unless marked 🧑)

Lion loses in three small benchmarks because it calls the kernel and wakes sleeping threads more often than Tokio. For cases 2 and 3 we proved the main cause, for case 1 only a quarter of the gap.
Lion is unchanged. We propose two small changes, for cases 1 and 3; whoever maintains Lion can decide whether they are worth new proof work. Case 2 should wait for Lion's work-stealing runtime, in which idle workers take tasks from busy ones. It is unfinished, on a separate branch.

Lion and Tokio are both runtimes: libraries that run many small jobs ("tasks") on a few threads ("workers"). Tokio is the usual one for Rust; Lion is the one with machine-checked proofs. A worker without work sleeps. Waking it costs a call into the kernel and a thread switch. Tests use 4 workers unless stated, and Tokio 1.52.3. 1 us is a millionth of a second, 1 ns a thousandth of that.

| case | Lion | Tokio |
|---|---|---|
| 1. web server, new connection for each request: CPU per request | 51 us | 39 us |
| 2. start 100,000 empty tasks from outside the runtime: time per task | about 2050 ns | 458 ns |
| 3. `block_on` inside a task, on a job that pauses once and can go on at once | 583 ns | 22 ns |

## 1. A new connection for each request: 51 us against 39 us

**Lion signs every connection up with the kernel twice (proven, 2 to 3 us).** To learn when data arrives, a worker puts the connection on its own watch list in the kernel. The worker that accepts a connection signs it up, then hands it to another worker, which signs it up again and removes the first entry. We counted 2 sign-ups per request in Lion and 1 in Tokio, where all workers share one list. Handing the connection over before the first sign-up saved 3 us with spare CPU and 2 us with the server at its limit.

**The other 10 us or so probably come from more sleeping (not proven).** Lion's threads sleep 1.5 times per request, Tokio's 0.5 times. Each Lion worker sees only its own connections, so it runs out of work sooner. When we made each Tokio worker accept and watch its own connections too, Tokio rose to 1.0 sleeps and 49 us, about Lion's level. We did not try the reverse, a shared list in Lion. This part matters only while the server has CPU to spare: with 2 workers on 2 fully used CPUs, a request cost 38.6 us in Lion and 35.5 us in Tokio, and signing up twice explains 2 of those 3 us.

**Proposal:** sign a connection up only when it first has to wait. By then it is with its final worker. We have not built this, so its effect on the proofs is unknown. We propose nothing for the sleeping: a shared list would be a different design.

## 2. Starting many tasks from outside: 2050 ns against 458 ns

**Lion wakes a worker for almost every task (proven).** It deals tasks out in turn: first to worker A, the next to B, and so on. An empty task is done before the worker's next one arrives, so the worker sleeps again: 0.93 sleeps per task, against 0.07 in Tokio. When workers looked for new work for 2 us before sleeping, the time fell to about 400 ns.

**Tokio avoids this with one shared queue and a rule.** Its check [reads](https://github.com/tokio-rs/tokio/blob/tokio-1.52.3/tokio/src/runtime/scheduler/multi_thread/idle.rs#L153-L156) `state.num_searching() == 0 && state.num_unparked() < self.num_workers`: wake somebody only if no awake worker is already looking for work and at least one is asleep. If the last looking worker finds a task, it [wakes one more](https://github.com/tokio-rs/tokio/blob/tokio-1.52.3/tokio/src/runtime/scheduler/multi_thread/worker.rs#L1479-L1487).

What we tried in a throwaway copy of Lion, and what it costs:

| idea | time per task | drawback |
|---|---|---|
| look for work 2 us before sleeping | about 400 ns | 2 us more CPU for each task that comes alone; case 1 rises from 51 to 55 us |
| give 16 tasks in a row to one worker | 396 ns | 16 tasks of 100 us each finish after 1215 instead of 422 us: one worker got 12 of them, and Lion tasks never change worker |
| start 1 task per worker, which starts the rest | 261 ns | the program must know that it has a batch; no change to Lion |

**Proposal:** no change to the current runtime. The real fix is the work-stealing runtime, which took 489 ns here. Until then, tell users who start big batches about the last idea. For 4 workers:

```rust
for part in split(jobs, 4) {
  runtime.spawn(async move { for job in part { lion::spawn(job); } });
}
```

How we chose: three agents judged the ideas separately, one of them told to argue against all, then read each other's reasons.
- question: what to propose for starting many tasks on sleeping workers?
- choice: the last idea, all three. The other two make common cases slower
- strongest objection: it helps only people who know that they have a batch and read the advice. A plain loop moved over from Tokio stays about 4.5 times slower. In a batch of only 64 tasks the idea takes 984 ns per task, since waking 4 threads is shared by fewer tasks; Tokio takes 577

## 3. Waiting inside a task: 583 ns against 22 ns

**Lion asks the kernel for news at every pause (proven).** `block_on` makes a thread wait for one job. A task may call it too; in Tokio only inside `block_in_place`, which we used there. Lion then runs a small loop: run the job until it pauses, ask the kernel for network events, repeat. We counted exactly 1 kernel call per pause. Asking only at every 128th pause gave 65 to 67 ns. We did not trace the remaining 45 ns. Tokio [makes no such call](https://github.com/tokio-rs/tokio/blob/tokio-1.52.3/tokio/src/runtime/scheduler/multi_thread/mod.rs#L87-L94), because its other workers fetch the events. In Lion each worker has its own list of connections, so nobody else fetches them.

**Proposal:** if the job can go on at once after a pause, ask only every 128th time. A job that really waits, say for the network, asks and sleeps as today. Lion's main loop already has such an interval. The price: if the job computes for long between pauses, network events may wait for up to 128 of these stretches. How often real programs do this we do not know; it is a rare pattern, so this has the lowest priority.

## What was checked
- each cause called proven was switched off in a throwaway copy of Lion or in the test program, and the time fell by the amount given above
- numbers are middle values of 3 to 7 runs on reserved CPUs of one shared machine; expect a few percent either way
- the proofs were not rerun: no proposal is built, and the experiments skipped them
- tasks in case 2 are empty. The more real work a task does, the less all this matters. We know of no user who has complained
