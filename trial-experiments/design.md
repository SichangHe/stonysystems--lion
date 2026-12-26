# Where should Lion put a woken task? Experiment design
(authored by agents unless marked 🧑)

State: design, Dec 25, 2026. Nothing here is a result, except the check of the machine in section 3.

## 1. Question

A runtime runs many small **tasks** on a few threads, the **workers**. Each worker has a queue of tasks that are ready to run, and an idle worker **steals** from the queues of others. A task that waits, e.g., for data from a socket, is in no queue. When the data comes, someone **wakes** the task: puts it into a queue again. Two choices are open:

- **Which queue?** That of the worker that wakes the task (**waker's queue**, as Tokio does), or that of the worker that ran it last (**last worker's queue**, 🧑's choice for Lion).
- **Which place in the queue?** At the end, or in Tokio's **last-in-first-out slot**: the task woken last runs next, before all others, and nobody can steal it. After three such runs in a row, a worker must take a task from its queue.

We ask what each choice does to the latency (P50, P90, P99, and the longest), the most throughput, and the CPU time per request of real programs. **Lion's results decide. Tokio is the baseline to compare with.**

What we expect, to be proven wrong:
- The slot shortens P50 where two tasks take turns, as in a web app and its database connection, and lengthens P99, as nobody can steal the task in it.
- The waker's queue saves wakes of other workers, but moves tasks away from the memory they used last. On Lion it also needs a second lock for each task that changes its worker.

## 2. What we compare

Both choices, on both runtimes. Every figure shows every row, or says why one is missing.

| name in all figures | runtime | queue | slot |
|---|---|---|---|
| Lion as planned | Lion | last worker's | no |
| Lion + slot | Lion | last worker's | yes |
| Lion + waker's queue | Lion | waker's | no |
| Lion + both | Lion | waker's | yes |
| Changed Tokio, 4 rows | Tokio 1.55 with Lion's kind of queue | each | each |
| Released Tokio | Tokio 1.55 | waker's | yes |

- **Lion** is the branch `wake-limit`: one queue with a lock for each worker, stealing, and the newest fixes. The branch named `everything` has more of Tokio's functions, but an older scheduler, so its speed would not tell us Lion's.
- **Tokio, changed** has Lion's queue (a lock around a `VecDeque`, no global queue), so that only the two choices differ between its four rows. Tokio as released also has a global queue and a queue without a lock.
- In each runtime, one compiled program has all four variants, and a setting at the start picks one. So the variants do not differ in how the compiler laid out the code.
- On Lion, the slot and the waker's queue are trial code without proofs. If one of them wins, it still has to be proven.

## 3. Does each run get the same resources?

**We cannot guarantee it on this machine, so we measure it for each run, and repeat the runs that were disturbed.** The machine is shared, and we have no right to keep other users' programs off our CPUs. The kernel does tell us how long a thread was ready but had to wait for its CPU.

First check (Dec 25, 11:30, other users kept about 7% of the machine busy): 8 threads, each on a CPU of its own, repeated the same 52 µs of arithmetic for 12 s, four times. They waited for their CPU at most 0.02% of the time. The P99 of a repeat was 7 to 8% above the median, and the longest delay was 1 ms.

**The machine:** one AMD EPYC 7763 with 64 cores (8 groups of 8, each group with 32 MB of L3 cache), two hardware threads per core, 256 GB of memory, Linux 5.15. The clock speed varies between 1.5 and 3.5 GHz, and we may not fix it, so we record it. All programs, clients too, are built with the same Rust compiler and run on this machine, over its loopback network.

**The same for all runs:**
- The program under test: 8 workers on 8 cores that share one L3 cache. The second hardware thread of each core stays free of our programs. No limit on memory: we record how much it used.
- The load generator, and the database if there is one: other cores, with another L3 cache.
- Files and databases lie in memory. No run uses the disk.
- A new process for each run, 4 s to warm up, 10 s of measuring, the same requests at the same moments.

**Recorded in each run, and shown in the report:** CPU time of the program, CPU time of others on its 8 cores and their second threads, time ready but not running, clock speed, memory, and how late the load generator sent each request.

**The load generator never sleeps.** Our first one did, as most do. Other programs then took its CPUs, and it sent about 0.4% of the requests 2 to 3 ms late, which made the P99 of the web app vary by a factor of 2 between equal runs. Now one thread on each of its 8 CPUs spins. At most 0.012% of the requests were over 0.1 ms late in 24 trial runs, and P99 varied by 8%.

**Changed on Dec 26, after 12 rounds of Skytable's workload B:** its load generator has 16 CPUs (16-31) instead of 8. With 8, it was too slow at 80% load (388,000 requests per second): of 395 runs, only 44 kept the limit below, and Lion's variants almost never did, although all variants had nearly the same share of late requests (medians 0.054 to 0.071%, limit 0.05%). With 16, two trial rounds had 0.012 to 0.024%. The reason is the load generator, not a result of a variant. The limits stay. Both workloads run again whole, 12 rounds each, and the report uses only those; the first 12 rounds of B stay in the raw data. The other programs send fewer requests and kept the limit.

**Which runs count** is decided by limits that we fixed from runs of Lion as planned alone, before the first comparison. A run is repeated if over 0.05% of the requests were sent over 0.1 ms late, if other programs used more than 0.8 of the 8 second hardware threads, or more than 0.5 of the 8 cores. These causes lie outside of the program. We do not reject runs for what may depend on the variant, such as the time its threads waited for a CPU, but we show it. All runs stay in the raw data, and the report says how many of each variant were repeated.

**How far to trust a difference:**
- Runs come in rounds. A round has each variant once, in random order, so a slow hour hits all of them alike.
- Lion as planned is in each round **twice**, under two names. Whatever differs between these twins is noise. A smaller difference between variants counts as no difference.
- 12 rounds, a number that we do not change after we see results. We compare within rounds, and give 95% intervals.

## 4. Real programs carry the argument

They run unchanged: the crate `tokio-on-lion` has Tokio's name and interface, with Lion inside.

| program | what it does | load | why it is here | on Lion |
|---|---|---|---|---|
| static-web-server | sends compressed files | the pages of Rust's documentation | much computing, uneven requests | runs |
| axum with PostgreSQL | web app with a database | the pages of the TechEmpower benchmark | tasks that wait for each other | runs |
| Pingora | Cloudflare's proxy | web pages through the proxy | mostly sockets, little computing | runs |
| Skytable | key-value database | reads and writes in the shares of the YCSB benchmark | tiny requests | runs |

All four give right answers on Lion under load. For the last two, the crate `tokio-on-lion` got more functions, e.g., signals.

- **Pingora** forwards to a static-web-server on 16 other cores, which sends the pages of Rust's documentation uncompressed.
- **Skytable** holds 100,000 values of 1,000 bytes. Few keys are popular (Zipf's law, exponent 0.99). We run it twice: with 95% reads (YCSB's workload B) and with 50% (workload A). Each of its runs takes 12 s longer than others, for logins and data, so it gets three load levels (40, 60, 80%) and full speed.

**Load:** requests come at random moments (Poisson), whether or not earlier ones are answered, as from many independent users. Except for Skytable, we send 20, 40, 60, 80, and 90% of the most that released Tokio can handle, the same rate for all variants. We also measure the most that each variant itself can handle.

## 5. Made-up programs only explain

They answer "why", and never "which is better". We run one only when a real program shows a difference:
- two tasks that wake each other: what the slot saves
- one long task among short ones: what waits behind it
- tasks that touch 0 to 128 KB of their own memory: what moving to another worker costs

In the real programs, we also split the time of each request: waiting in a queue, running, and waiting for a socket or another task. And we count steals, wakes of other workers, and system calls.

## 6. Figures

1. For each real program: load on the horizontal axis, P99 on the vertical axis, one line per variant with its name beside it.
2. For each real program and variant: how many percent better or worse than Lion as planned, with its interval, on a gray band that shows the noise from the twins.
3. Where a request spends its time, as stacked bars, for the cases that differ.

## 7. Known differences between Lion and Tokio

- Tokio pauses a task after many operations in a row. This Lion does not yet, so a busy connection can hold its worker longer.
- In Tokio, one worker watches all sockets. In Lion, each worker watches its own, and nobody else does while it runs a long task.

So a gap between Lion and Tokio need not come from the two choices. Only a comparison inside one runtime tells what a choice does.
