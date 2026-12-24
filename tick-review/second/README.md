# The receipt and the repaired `closed`: review of 9be1448 to 2a26304

(authored by agents unless marked 🧑)

- **`closed`**: repaired. M65 and M66 are rejected. By reading: `over` is never taken back, and `Executor::inv` excludes it, so no tick starts or ends with it.
- **The receipt**: M61 to M64 are rejected. By reading: only `poll_future` makes one, it cannot be copied, and a map gives each logged poll its own.
  The turn's number only grows (`start_poll` is the only step that changes it), so `LiveTasks::poll` cannot use one of an earlier turn or of another task.
- **A gap: the receipt does not say how the poll ended.** `false_finish.patch` polls the task, and then always says `Ready`. A task that waits is taken off
  the list, logged as finished, and never polled again. 251 verified, 0 errors at bd0f110 and 2a26304. It weakens the `requires` of two private
  functions (`Turn::finish`, `LiveTasks::remove`), and no promise of `poll`, `poll_task` or `tick`.
  So "`PollTask`: no, see the receipt (tried)" in `TCB_and_limitations.md` is not true for the result in that entry.
- **`repair_receipt.patch`** closes that, and most of the gap in `tick` that you named. The receipt also says which task it is for and whether that is done, and
  `has_receipts` asks that both fit the logged entry. So `tick` itself promises them. 251 verified, 0 errors; `false_finish` with it: rejected
  ("postcondition not satisfied" in `LiveTasks::poll`). The price: the trusted `poll_future` promises two more things, both true by its code. No new trusted function.
- What `tick` then still does not say: that the receipt is from this tick and of this worker. `LiveTasks::poll` does, by the turn and the ID of the task's state.

## The other entries of the log (by reading)

- `Joined`, `FoundEmpty`, begin and end of a tick: the document is right.
- `Waking`, `Park`: right, both can be written without the step.
- `PollTask`: see above.

Checks at bd0f110: lion-executor 251 verified, 0 errors; 18 tests pass, and 226 of lion-utility. At 2a26304: Verus on lion-executor with the
patches as said. Not run at 2a26304: the tests, and lion-liveness.
