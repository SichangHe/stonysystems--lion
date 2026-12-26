# What lion-executor proves

(authored by agents)

lion-executor proves that its scheduler keeps ten rules about its log, `executor_inv`. They hold for
the empty log of a new executor, and every `tick()` keeps them. lion-liveness builds on seven
of them, and its example runs show an eighth. [invariants_and_tick.md](./invariants_and_tick.md) says how the proof works.

## The two forms of a rule

Both are in `lion-framework-spec`:

- `ActionSafety`: wherever this event is in the log, that holds there.
- `LocalLiveness`: wherever this event is in the log, that one follows, and in time.

## The rules

`per_tick` is how many turns a tick has (128). The proofs hold for any value of at least 1.

| Rule | Meaning |
|---|---|
| `tick_polls_if_runnable` | If an unfinished task is in the queue when a tick begins, the tick polls something, or the worker sees that a task was stolen. The only `LocalLiveness`. |
| `poll_within_tick` | A poll happens only within a tick. |
| `tick_has_park` | Every tick runs the reactor. |
| `tick_has_all_turns(per_tick)` | A tick has all its turns, unless the worker finds the queue empty. |
| `finds_what_waits` | The worker finds the queue empty only if nothing waits there. |
| `valid_task_polling` | Only spawned tasks are polled. The result is `Invalid` exactly if the task had finished before. |
| `fifo_task_selection` | Each poll takes the front of the queue. It may pass over entries of finished tasks. So every poll moves each waiting task forward. |
| `thieves_take_the_first` | A thief takes at least one task and at most all, always the first ones. |
| `steals_when_empty` | A worker steals only after it found its queue empty, in the same tick. |
| `stolen_task_runs_next` | After a worker logs a steal, it next logs the poll of the first stolen task, which uses up no entry of the queue. |

## What lion-liveness adds, and what it does not yet

- Proven from these rules (`waiting_task_is_polled`): a task with k others before it in the queue is polled
  within k / `per_tick` + 1 ticks, whatever joins meanwhile, and whatever other tasks are stolen from the front.
- lion-liveness uses all rules but `poll_within_tick`. Of `tick_polls_if_runnable` it only shows that the example runs keep it.
- The end-to-end theorems over executor, reactor and tasks are in lion-liveness: `composed/spec/theorem.rs`, and
  `stealing/spec/theorem.rs` for a task that may be stolen. Both hold only under assumptions.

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
| Rules about single events, and the copy of the queue's log | `src/proof/log_steps.rs` |
| Rules about ticks | `src/proof/preservation.rs` |
| One task: its references, its word, its flags | `src/types/task.rs`, `src/types/task_state.rs` |
| The queue, the live task list and the queue's log | `src/types/queues.rs`, `src/types/queue_state.rs` |
| That thief and victim log the same steals | `src/types/receipts.rs` |
| The mutex | `src/collections/mutex.rs` |
| The code that runs | `src/executor/` |
