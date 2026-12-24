# Invariants and how `tick()` is verified

(authored by agents)

The executor keeps a ghost log of what it does. Its rules are claims about that log. Two kinds of
invariant lead there: one ties the log to the real data, the other is about the log alone. See
also [proof_outline.md](./proof_outline.md).

## The log and the real data: `Executor::inv`

Defined in `src/executor/inv.rs`. Every step of the executor requires and ensures it.

| Part | Meaning |
|---|---|
| `queue_ok` | The local queue, as the executor last saw it, holds one by one the tasks that the log implies. Each is live, and none is there twice. |
| `parts_ok` | The queues, the live set and the tokens belong to this executor, and the three numbers of the runtime are at least 1. |
| `log_ok`: live tasks | A task is live exactly if the log names it as spawned and not as finished. |
| `log_ok`: turns | `turns_left` and the polls since the last look at the global queue first add up to the look interval. |
| `log_ok`: yields | The tasks that yielded and were not taken out again are those that the live set counts, and each has an entry in the global queue (`yields_are_queued`). |
| `log_ok`: two logs | The looks in the worker's log are the looks in the global log (`logs_agree`), and that log is first in, first out. |
| `log_ok`: sleeps | There are as many `Park` entries as sleeps. |
| `steps_ok` | Every event was allowed when it was logged. See below. |

`Executor::new` proves `inv` for the empty log.

### Two queues, two logs

- **The local queue** takes wakes and spawns on the worker's own thread, at once and at the back. That
  can happen during a poll or a sleep, when the executor cannot log it. `QueueSm`
  (`src/types/queues.rs`) keeps the history of all that joined. Only the executor takes tasks out,
  so what it saw is always the beginning of the real history. When it looks again, it logs what
  joined since: in `PollTask`, in `Park`, or in an entry `Wakes`, which it writes only if there is something.
- **The global queue** takes tasks that other threads spawn or wake, and tasks that yield. Its log
  (`lion_executor_spec::global_log`) has four events: `Waking`, `Joined`, `Taken`, `FoundEmpty`. Any thread
  writes the first two, only the worker the others. The worker logs each look also in its own log,
  as `TakeGlobal`.
- `Waking(tid)` is written in the same atomic step in which another thread wins the wake of an idle
  task. The task joins in a later step, and the system may hold up that thread in between. That
  every `Waking` is followed by its `Joined` is proven nowhere, and not yet assumed anywhere.

### When the worker looks at the global queue

- Before the local queue, once every `look_interval` turns (61). The task it finds runs next.
- When the local queue is empty: up to `batch` tasks (128), to the back of the local queue.
- Before it sleeps, in the same way. It sleeps only if that look finds nothing.

### Each task

One atomic byte says what state the task is in (`src/types/task_state.rs`). Any thread may set the
bit `QUEUED`. Whoever sets it on an idle task has won the wake, and only that one puts the task into
a queue. These facts hold between any two atomic steps of any thread:

- A task that is woken, running, or waiting after a yield has exactly one ticket. A place answers for it:
  a queue, the poll that is running, or the thread that won the wake (`Place`).
- A task woken during its poll does not go idle afterwards.
- The count equals the references held, and the last one frees the task.
- While a reference is held, no other task gets the same address.

What of this is not proven, above all about memory ordering, is in
[TCB_and_limitations.md](../../TCB_and_limitations.md).

### A sleep must show in the log at once

The executor owns a `SleepToken`. `park_action`, the only sleep, puts it to `Asleep`, and
`look_after_sleep` puts it back to `Awake` and counts one more sleep. `inv` demands `Awake`. So a park
that sleeps twice for one entry, or logs before it looks, does not verify.

## The log alone: `executor_inv`

Defined in `src/proof/invariants.rs`. The rules themselves are in `lion-executor-spec/src/invariants/`,
which lion-liveness uses too. [proof_outline.md](./proof_outline.md) lists all nine.

They are proven in two ways:

1. **Rules about single events** (five of them) are checked once, when the event is logged:
   `event_ok` in `src/proof/log_steps.rs` is a claim about the event and the log before it. `steps_ok`
   says that it held for all events, and `steps_follow_rules` derives the rules.
2. **Rules about whole ticks** (four: `tick_has_park`, `poll_within_tick`, `tick_polls_if_runnable`,
   `tick_looks_at_global`) need the shape of a tick. `tick()` (`src/executor/tick.rs`) records what
   each of its parts adds to the log, and `executor_inv_after_tick`
   (`src/proof/preservation.rs`) derives all rules for the longer log.

So `park`, `poll_task` and `next_task` carry `inv` but not `executor_inv`. Only `tick()` requires
and ensures both.

## A tick

1. Log the begin, and what joined since the last tick.
2. Poll until the tick had its turns (`event_interval`, 128) or nothing is left.
3. `park`: run the reactor. Sleep only if there is nothing to do.
4. Poll again, with the turns that are left.
5. Log the end.

## What is trusted here

- `Executor::new` proves both `inv` and `executor_inv` for the empty log, and `tick()` keeps both.
- The loop in `block_on` (`src/lib.rs`), which calls `tick()`, is plain Rust. Verus does not check that
  it upholds what `tick()` requires.
