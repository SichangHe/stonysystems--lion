# What lion-executor proves

(authored by agents)

lion-executor proves that its scheduler keeps nine rules about its log, `executor_inv`. They hold for
the empty log of a new executor, and every `tick()` keeps them. lion-liveness builds on eight
of them. [invariants_and_tick.md](./invariants_and_tick.md) says how the proof works.

## The two forms of a rule

Both are in `lion-framework-spec`:

- `ActionSafety`: wherever this event is in the log, that holds there.
- `LocalLiveness`: wherever this event is in the log, that one follows, and in time.

## The rules

`every` is the look interval (61), `per_tick` the turns of a tick (128). The proofs hold for any
values of at least 1.

| Rule | Meaning |
|---|---|
| `tick_polls_if_runnable` | If an unfinished task is in the local queue when a tick begins, the tick polls something. The only `LocalLiveness`. |
| `poll_within_tick` | A poll happens only within a tick. |
| `tick_has_park` | Every tick runs the reactor. |
| `tick_looks_at_global(per_tick)` | A tick has all its turns, unless the local queue is empty even after a look at the global queue. |
| `valid_task_polling` | Only spawned tasks are polled. The result is `Invalid` exactly if the task had finished before. |
| `fifo_task_selection` | Each poll takes the front of the queue. It may pass over entries of finished tasks. So every poll moves each waiting task forward. |
| `looks_first_often(every)` | Fewer than `every` polls pass between two looks at the global queue before the local one. So local tasks do not hold up those of other threads. |
| `looks_first_rarely(every)` | At least `every` polls lie between two such looks. So tasks of other threads do not hold up the local ones, if `every` is at least 2. |
| `takes_only_waiting_yields` | The worker takes no more yields out of the global queue than there were. |

Also proven, for the global queue (`lion-executor-spec/src/global_log.rs`): the entry with k others before
it is what the worker finds at its look number k + 1, whatever joins meanwhile. This needs
`first_in_first_out`, which is trusted of the channel.

## What lion-liveness adds, and what it does not yet

- Proven from these rules: how many ticks a task waits in the global queue (`entry_is_taken`), and how
  many in the local one (`executor_drain_env_response_within`).
- lion-liveness uses all rules but `poll_within_tick`.
- **The joined theorem over executor, reactor and tasks is not on this branch.** It fits the
  executor from before the global queue. A version for exactly one worker is on branch
  `one-worker-theorem`.

Both crates take rules and events from `lion-executor-spec`, so the two sides cannot drift apart.

## Trust

There is no `assume` and no `admit`. What is trusted is listed one by one in
[TCB_and_limitations.md](../../TCB_and_limitations.md).

`verify.sh` runs the proof.

## Where things are

| What | Where |
|---|---|
| Rules, events, the queue that the log implies | `lion-executor-spec/src/` |
| All rules together | `src/proof/invariants.rs` (`executor_inv`) |
| Rules about single events | `src/proof/log_steps.rs` |
| Rules about ticks | `src/proof/preservation.rs` |
| The two logs | `src/proof/global_log.rs`, `src/types/global_queue.rs` |
| Tasks, tickets, bits | `src/types/task.rs`, `src/types/task_state.rs` |
| Queues | `src/types/queues.rs` |
| The code that runs | `src/executor/` |
