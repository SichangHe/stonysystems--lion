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
| the queue | The tasks that waited when the worker last looked are, one by one, those that its log implies. None is there twice. |
| live tasks | A task is live, or new in the queue, exactly if the log names it as spawned and not as finished. |
| `is_awake` | There are as many `Park` entries as sleeps, and the worker has looked at the queue since the last one. |

`Executor::new` proves `inv` for the empty log.

### One queue, two logs

- **The queue** (`src/types/queues.rs`) is a mutex around a `VecDeque`. Any thread adds tasks at the back: new
  ones, woken ones, and tasks that yield, which is a wake by the task itself. Only the worker takes tasks out,
  at the front.
- **The queue's log** (`QueueSm` in `src/types/queue_state.rs`) is written at once, by any thread. `Waking(tid)` is
  written in the same atomic step in which a thread wins the wake of an idle task. `Joined` is written when the task gets
  its place, while that thread has the lock. The system may hold up the thread in between. That every
  `Waking` is followed by its `Joined` is not proven. The theorem will assume it, with a bound.
- **The worker's log** also has the worker's own events: polls, parks, and looks that found the queue empty. The worker
  cannot name what others do at the time they do it. So whenever it has the lock, it copies to its log what is new
  in the queue's. It does that at every turn and after every sleep.

No waker, destructor or future runs while the lock is held.

### Each task

One atomic byte says what state the task is in (`src/types/task_state.rs`). Any thread may set the
bit `QUEUED`. Whoever sets it on an idle task has won the wake, and only that one puts the task into
the queue. If a task is woken during its poll, the worker wins that wake in the step that ends the
poll. These facts hold between any two atomic steps of any thread:

- A task that is woken or running has exactly one ticket. A place answers for it:
  the queue, the poll that is running, or the thread that won the wake (`Place`).
- A task woken during its poll does not go idle afterwards.
- The count equals the references held, and the last one frees the task.
- While a reference is held, no other task gets the same address.

What of this is not proven, above all about memory ordering, is in
[TCB_and_limitations.md](../../TCB_and_limitations.md).

### A sleep must show in the log at once

The executor owns a `SleepToken`. `park_action`, the only sleep, puts it to `Asleep`, and
`look_after_sleep` puts it back to `Awake` and counts one more sleep. `inv` demands `Awake`. So a park
that sleeps twice for one entry, or that does not look afterwards, does not verify.

## The log alone: `executor_inv`

Defined in `src/proof/invariants.rs`. The rules themselves are in `lion-executor-spec/src/invariants/`,
which lion-liveness uses too. [proof_outline.md](./proof_outline.md) lists all seven.

They are proven in two ways:

1. **Rules about single events** (three of them) are checked once, when the event is logged:
   `event_ok` in `src/proof/log_steps.rs` is a claim about the event and the log before it. `steps_ok`
   says that it held for all events, and `steps_follow_rules` derives the rules.
2. **Rules about whole ticks** (four: `tick_has_park`, `poll_within_tick`, `tick_polls_if_runnable`,
   `tick_has_all_turns`) need the shape of a tick. `tick()` (`src/executor/tick.rs`) records what
   each of its parts adds to the log, and `executor_inv_after_tick`
   (`src/proof/preservation.rs`) derives all rules for the longer log.

So `park`, `poll_task` and `next_task` carry `inv` but not `executor_inv`. Only `tick()` requires
and ensures both.

## A tick

1. Log the begin.
2. Poll until the tick had its turns (`event_interval`, 128) or the queue is empty.
3. `park`: run the reactor. Sleep only if there is nothing to do.
4. Poll again, with the turns that are left.
5. Log the end.

## What is trusted here

- `Executor::new` proves both `inv` and `executor_inv` for the empty log, and `tick()` keeps both.
- The loop in `block_on` (`src/lib.rs`), which calls `tick()`, is plain Rust. Verus does not check that
  it upholds what `tick()` requires.
