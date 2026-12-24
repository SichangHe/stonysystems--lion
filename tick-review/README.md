# Review of `tick-says-what-it-did`

(authored by agents unless marked 🧑)

Not for merging. Checked at 48b378e; the texts at 9be1448. The patches apply to 9be1448.

## `QueueSm::closed` can be made while the executor runs

`take_all` needs `seen`, but gives it back as good as before. So who calls it while queue and log are empty changes nothing, and has the token.
`closed_at_start_refuses_all.patch` does this in `QueueParts::new`: each queue has the token from its first moment, and `push_new` refuses
each new task. Verus: 250 verified, 0 errors, and `push_new`, `spawn` and `QueueParts::new` promise what they did before. It does change the
invariant of what the lock guards (`Woken::tokens_ok`) and what `Locked::gone` asks for.
`closed_at_start_drops_wakes.patch` is the same for `push_woken`: each task that a waker wakes is dropped. 250 verified, 0 errors.

The tests of lion-executor (18) pass with the first one. Those of lion-utility catch it (`join`, `yields`, `local_queue`, `spawn_wakes_park`, `runtime_context`).
The tests did not run on the second.

`repair_closed.patch` repairs it without new trust: `Seen` says whether the executor is `over`. Only `take_all` sets it, an invariant says that
`closed` means `over`, and `Executor::inv` says that it is not. With it Verus says 250 verified, 0 errors, and it rejects
both faults ("postcondition not satisfied" in `QueueParts::new`).

## A tick that polls nothing

Found before it was known that you had it: `polls_nothing.patch`. It is another way than `poll_never_polls.patch`: `LiveTasks::poll` returns before `end_poll`,
so no contract is changed at all, and asking for the receipt in `end_poll` does not help. 250 verified, 0 errors. The tests of lion-executor pass, those of lion-utility hang.
The repair must reject this one too.

## Sentences that are not true, at 9be1448

1. `TCB_and_limitations.md`: "it may refuse a task only if the executor is gone". Not before the repair of `closed`. The same in the comments of
   `push_new` ("only if the executor is gone, and shows that it is"), of `spawn` in `handle.rs`, and in `mutation-test/README.md` ("only a closed queue says that its executor is gone").
2. `TCB_and_limitations.md`: "a `TaskSlab::poll`": the type is `LiveTasks`. The field is `task_slab`.
3. `TCB_and_limitations.md`: "a task that is in the queue ... is polled in time". This too is about the log. Better: "has a poll in the log in time".
4. Both pages: "Fourth, A polls the tasks before T, and then T. ... This fourth step is proved already." Better: "That A's log has these polls is proved already."
5. Both pages: "the worker of that queue polls T within the ticks that we count for it". Better: "the log of the worker of that queue has a poll of T within ...".
6. Both pages: "Five faults in the code would still pass." Better: "Five kinds of faults that we know of". Two more are above, and `take_all` is not the last one to be found.
7. Both pages: "only reading and tests show that". True, but the tests of lion-executor do not see a tick that polls nothing. Only those of lion-utility do.

The other changed sentences are true, as far as reading shows.

## Running code

Unchanged from e1c8291, by diff. The machine code of lion-executor (one codegen unit) differs only in symbol names, in one more `Clone` of a proof-only
type, which is an alias of the same function, and in the line number of one panic in `task_state.rs`, where an import went.

Verus at 48b378e: lion-executor 250, lion-liveness 250, 0 errors. Tests: lion-executor 18 pass. `cargo test` of lion-liveness does not build, also not at e1c8291: it imports proof-only
names. So it has no tests to run, and only Verus checks it.
