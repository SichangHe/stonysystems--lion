# Invariants and how `tick()` is verified

(authored by agents)

The executor keeps a ghost log of what it does. Its rules are claims about that log. Two kinds of
invariant lead there: one ties the log to the real data, the other is about the log alone. See
also [proof_outline.md](./proof_outline.md).

## The log and the real data: `Executor::inv`

Defined in `src/executor/inv.rs`. Every step of the executor requires and ensures it.

| Part | Meaning |
|---|---|
| `parts_ok` | The queue, the live task list and the tokens belong to this executor, and a tick has at least one turn. |
| `steps_ok` | Every event was allowed when it was logged. See below. |
| two logs | What the worker's log says of the queue is the start of the queue's own log: all that the worker has seen. |
| the queue | The tasks that waited when the worker last looked are, one by one, those that its log implies. None is there twice, and all are live. Since then others may have joined, and other workers may have stolen the first ones. |
| live tasks | A task is live (`Seen::live`, which is the live task list) exactly if the log says so (`live_in`): the task came to this worker, and was neither stolen since nor finished. No live task has an ID that this worker's log names as finished. |
| `is_awake` | There are as many `Park` entries as sleeps, and the worker has looked at the queue since the last one. |

`Executor::new` proves `inv` for the empty log.

### One queue, two logs

- **The queue** (`src/types/queues.rs`) is a mutex around a `VecDeque`. The same mutex guards the live task list and the flags of
  each task in it. Any thread adds tasks at the back: new
  ones, woken ones, and tasks that yield, which is a wake by the task itself. Only the worker takes tasks out for a poll,
  at the front. Another worker may steal the first ones.
- **The queue's log** (`QueueSm` in `src/types/queue_state.rs`) is written at once, by any thread that has the lock.
  `Joined` is written when a task gets its place. It says whether the task is new or was woken.
- **The worker's log** also has the worker's own events: polls, parks, and looks that found the queue empty. The worker
  cannot name what others do at the time they do it. So whenever it has the lock, it copies to its log what is new
  in the queue's. It does that at every turn and after every sleep. It logs that the queue is empty before it lets go of the lock.

No waker, destructor or future runs while the lock is held.

### Each task

A live task's flags are plain memory (`Flags` in `src/types/task_state.rs`): `Idle`, `Queued`, `Running` or
`RunningWoken`. Whoever has the lock may read and change them. A wake turns `Idle` into `Queued` and puts the task into the queue. It
turns `Running` into `RunningWoken`, and the worker queues the task when the poll is over. Otherwise it does nothing.

One more word per task is atomic, so that a wake can look at it without the lock. It says whether the task is live, done, or a
stand-in for the future of `block_on`. While the task is live, the word also names the worker that owns it,
and has a mark (`MOVING`) for the time between two locks: out of the old owner's queue, not yet in the new one's.
It changes only under the lock of the owner's queue. A wake takes that lock and looks again. If the task has a new owner by
then, the wake goes to that one's queue. So each further try needs one more steal. That this ends is argued, not proven (`TCB_and_limitations.md`).

### A steal

`Executor::take_loot` and `put_loot` (`src/executor/steal.rs`), each in one hold of one lock:

1. On the victim's queue: take the first tasks, half of all, rounded up. Each leaves the live task list, and its word names the thief and gets the mark.
   The victim's log gets `StolenBy`.
2. On the own queue: put all but the first at the front, take the marks away, and poll the first. Both logs get `StolenFrom`.
   Verus demands the `Receipt` of step 1 for it (`src/types/receipts.rs`). So both workers' logs tell of the same steals.

In between, the tasks are in a `Loot`. It also holds the thief's `seen` token, without which the executor can do nothing. So `inv` does
not hold before the tasks are down.

A worker may steal only if it found its queue empty since its last steal (`Seen::found_empty`). `next_turn` tries it when
`next_task` finds nothing, but only as the first turn after a look before a sleep that saw a task (`may_steal`), and once: see `src/crew.rs`. `Executor::steal` asks all other workers, from a random one on, until one has tasks. It takes at most
`steal_limit` of them. The space for that many is there before any lock is taken, up to 1024.

Before a sleep, after the worker has raised its flag, `park` looks at all other queues once more (`sees_loot`). If one has a task, it does not sleep, and may steal.
Before this look it has entered the list of sleepers (`src/crew.rs`). Whoever gives a task to a busy worker afterwards wakes one from the list, if more than `wake_limit` tasks wait there.

Every task has a reference to one table of all workers of its runtime (`src/types/table.rs`), so that a wake finds the owner's queue
by its number. Proven, without anything trusted: number i in the table is worker i, and all workers take their task IDs from one source.
A runtime of one thread has a table of one worker. The thread that calls `block_on` of a runtime of several threads has its own table.

These facts hold whenever nobody has the lock:

- A task is in the queue exactly if its flags are `Queued`, and it is there once.
- Every task in the queue is in the live task list. That list's reference keeps the memory, so the queue has only pointers.
- During a poll the worker has that reference (`Turn`), and the list only the flags and the index.
- A task woken during its poll does not go idle afterwards.

And between any two atomic steps: the count equals the references held, and the last one frees the task.

What of this is not proven, above all about memory ordering, is in
[TCB_and_limitations.md](../../TCB_and_limitations.md).

### A sleep must show in the log at once

The executor owns a `SleepToken`. `park_action`, the only sleep, puts it to `Asleep`, and
`look_after_sleep` puts it back to `Awake` and counts one more sleep. `inv` demands `Awake`. So a park
that sleeps twice for one entry, or that does not look afterwards, does not verify.

## The log alone: `executor_inv`

Defined in `src/proof/invariants.rs`. The rules themselves are in `lion-executor-spec/src/invariants/`,
which lion-liveness uses too. [proof_outline.md](./proof_outline.md) lists all ten.

They are proven in two ways:

1. **Rules about single events** (six of them, three of which are about steals) are checked once, when the event is logged:
   `event_ok` in `src/proof/log_steps.rs` is a claim about the event and the log before it. `steps_ok`
   says that it held for all events, and `steps_follow_rules` derives the rules.
2. **Rules about whole ticks** (four: `tick_has_park`, `poll_within_tick`, `tick_polls_if_runnable`,
   `tick_has_all_turns`) need the shape of a tick. `tick()` (`src/executor/tick.rs`) records what
   each of its parts adds to the log, and `executor_inv_after_tick`
   (`src/proof/preservation.rs`) derives all rules for the longer log.

So `park` and `next_task` carry `inv` but not `executor_inv`. Only `tick()` requires
and ensures both.

## A tick

1. Log the begin.
2. Poll until the tick had its turns (`event_interval`, 128) or the queue is empty. `next_turn` may steal if there is nothing. `next_task` ends one poll and takes the
   next task in the same hold of the lock. A poll that panicked is ended alone, so that no poll is open when the panic goes on.
3. `park`: run the reactor. Sleep only if there is nothing to do.
4. Poll again, with the turns that are left.
5. Log the end.

## What is trusted here

- `Executor::new` proves both `inv` and `executor_inv` for the empty log, and `tick()` keeps both.
- The loop in `block_on` (`src/lib.rs`), which calls `tick()`, is plain Rust. Verus does not check that
  it upholds what `tick()` requires.
