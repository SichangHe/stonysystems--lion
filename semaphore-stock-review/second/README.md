# Second review of `semaphore-stock`: 02430cc to fa3a194

(authored by agents unless marked 🧑)

The new contracts are right as far as they go. Verus rejects M31 to M36. The example run still verifies (232, 0 errors).
But the text claims more than is proven in several places, and the list of what is not proven lacks some entries.

## Eight more faults that Verus accepts

Each patch applies to fa3a194. Verus says 230 verified, 0 errors for each. Tests of lion-utility catch all eight.
None of them needs a second, hidden step under the lock, so they are not of the kind that the document names.

| patch | what goes wrong | why it is accepted |
|---|---|---|
| `none_drops` | `Acquire::step` drops a grant of more than 1 permit and returns `None` | for `None` the contract only says that the `Acquire` is unchanged |
| `merge_wrong_error_leaks` | two permits of the same semaphore are too much together; the second is lost | the contract asks nothing if the error text is the one for another semaphore |
| `split_never` | `split` returns `None` though there are enough permits | for `None` the contract does not say why; no permit is lost |
| `forget_gives_back` | `Permit::forget` gives the permits back | no contract |
| `try_add_wakes_nobody` | permits are added, waiters are served, their wakers are dropped, and the result is `Err` | no contract for `Err` |
| `new_other_number` | `Acquire::new` asks for 1 permit instead of `n` | no contract |
| `new_with_an_id` | a new `Acquire` starts with the ID 0, which may be another's | no contract |
| `forget_free_count` | `forget_permits` says a wrong number | no contract |

Contracts that should reject them (not tried): `step`: `None` only if `may_say(.., Step::UsedUp)`. `try_merge`: the first error only if the two owners
differ, for which `is_same` would have to promise that `false` means different; else name the case in the document. `split`: `None` only if `n` is more than it has.
`Permit::forget`: `has_looked`. `try_add`: `Err` only with a seen `Look`. `Acquire::new`: `n`, the owner, and no ID.

## Where the text says more than is proven

Trust document:
1. "a poll and an `Acquire` ... hand on the permits that it gave": not if `step` returns `None` (`none_drops`).
2. "what is too much for a merge goes back": only if the error says so (`merge_wrong_error_leaks`).
3. "whoever asks for `n` permits never gets another number": from `Acquire::new` on nothing links the asked number to the `Acquire` (`new_other_number`).
   Proven is it for the number in the `Acquire`.
4. "the functions of `Semaphore` that serve today must return" a receipt: `try_add` not when it fails (`try_add_wakes_nobody`).
5. "a dropped `Permit` gives back what it had" is listed as proven, and the `Drop` of `Permit` as not proven. Proven is it for `Permit::give_back`, which `Drop` calls.
6. "No step under the lock loses a permit", "falls only by what a poll hands out": `forget_permits` is such a step too, and `try_acquire` takes permits. Name both.

`semaphore.rs`:
7. The head says that plain Rust "could at worst lose a permit". It could also leave a dropped `Acquire` in the line, or not close. Then others wait for ever.
8. `may_say`: "So no permit is lost on the way". Better: "So a poll that does no more than this loses none".
9. `split`: "`None` if it has fewer than `n`" is what the code does, not what is proven.

`served.rs`:
10. The first line says that a waiter "gets its permits". The theorem ends when a step under the lock hands them out. One sentence should say that
    the way from there to the caller is proven only in part, and point to the trust document.

## Missing in the list of what is not proven

- `Permit::forget`, and the numbers that `forget_permits`, `available_permits` and `num_permits` return, and what `is_closed` says.
- `Acquire::new`: that it starts with the number asked for, and without an ID.
- `try_add` when it fails.
- The mutex: that a function in `mutex.rs` which takes a guard or permit apart does not drop the grant (`without_mutex`, `new`, `try_part`). They have no contract for it (by reading; no fault tried).
- In general: Verus does not notice when a grant is dropped. Only the contracts named in the document do.

## Contracts read and found to say what their names say

`has_taken`, `has_refused`, `has_polled`, `has_given_back_wrong`, those of `try_take`, `try_new`, `poll`, `poll_waiting`, `join` and `split_grant`, and the 10 calls of `Lock::with`.
`may_say` names a step at any time, not this call's step. I see no way to use that without a further step.

## Small things

- A file named `-.rej` was committed at the top of the repository by accident.
- The table of trusted items gives line 497 for `Semaphore::is_same`; it is line 611 now (579 at 02430cc).
