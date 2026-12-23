# Lost wakes in the waiting queue: report, Dec 23 2026
(authored by agents)

**The proofs now reject all 32 bugs that we planted in Lion's synchronization code earlier; before, they missed 4. A
33rd kind, found while doing this, is still missed, and only a test guards against it.** Lion is an async runtime
in Rust, partly verified with the proof tool Verus. The 4 bugs were in the queue in which tasks wait for a mutex or
a semaphore. With such a bug, a task may sleep forever although it could go on.

## What was wrong
A task that waits leaves a "waker" in the queue, the handle to wake it. Verus checked that the queue hands
out only what was put in, but not that the right task is served, or any at all. The code that searches the
queue for a task was marked "trusted": Verus took its description as true without checking.

## What is proven now
- Every waiting task has its own number, and the search finds it by that number.
- Tasks are served in the order in which they came. The one exception is `notify_last`, whose purpose is to
  serve the last.
- A task that asked for 3 permits of a semaphore gets 3, not the number that another one asked for. This
  part is proven for the queue; that a task uses its own number is checked when the program runs.
- When a task is served, its waker is handed out.
- With a mutex or semaphore, no task stays unserved in the queue while what it waits for is free.

One trusted function fewer, the search, and no new one.

## What it cost
**Proof length: 283 lines, 2.6 times the 109 before.** The limit for going on without asking a panel of agents was
about twice. Keeping the old structure of the queue needed 408 lines, so the panel chose a simpler one: one
list, with a marker at the first task that still waits.

**Speed:** the same or better, but for two cases. Time per operation, medians of 28 or more runs on a shared
machine; differences below 2% are noise.

| what | before | after |
|---|---|---|
| mutex, nobody else wants it | 12.4 ns | 12.4 ns |
| semaphore, the same | 11.0 ns | 10.9 ns |
| mutex, 4 tasks compete | 144 ns | 129 ns |
| mutex, 1000 tasks compete | 310 ns | 140 ns |
| channel without a size limit, send and receive | 11.8 ns | **12.3 ns** |
| `notify_last`, 16 calls in a row | 27 ns | 20 ns |
| `notify_last`, 2000 calls in a row | 384 ns | **769 ns** |

The panel had allowed at most 3% more time; the two bold cases exceed that. We do not know why the channel is slower;
two attempts to fix it failed. `notify_last` steps back over all tasks that were served but did not run yet, so
the time per call grows with their number. A second panel accepted both.

## What is not proven
- The 33rd bug: a waiting task may come back with a new waker, and the queue must then replace the old one. Verus
  knows nothing about comparing wakers, so it misses it if the queue does not. A new test checks this.
- That a waker, once handed out, is really used to wake the task.
- That a task ever releases its mutex or permits.

## What was checked
All proofs pass, and so do the tests of the main `lion` crate and of the synchronization code. Besides the 32 bugs, we planted 17 others, mostly in the new
code: 16 are rejected, and the 17th is the 33rd bug above. Miri, a tool that finds wrong use of memory,
ran the tests of the queue, and all passed. After one group of them it complains that a helper thread is still ending
when the program ends; it does so with the old code too.

## Decisions by panels of three agents
- *What if the numbers run out?* The wait stops with an error. Strongest objection: more code for a case that would take
  580 years to reach.
- *Which queue?* One list with a marker. Strongest objection: it changes the code of the most used locks.
- *Add a trusted statement about how wakers compare, to catch the 33rd bug?* No, list it as a gap. Strongest objection:
  that bug stays possible.
- *Accept although two cases exceed the 3%?* Yes, and say so openly. Strongest objection: a limit that is waived after
  seeing the results means little.
