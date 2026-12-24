# Review of `semaphore-stock` 9795a9e

(authored by agents unless marked 🧑)

Not for merging. Each patch applies to `lion-utility/src/sync/semaphore.rs`, on 9795a9e and on `semaphore-stock-merged`.

`example.patch` is not a fault. It runs a semaphore with 1 permit: a user takes it, `b` waits, the user gives it back, `b` polls and gets it.
Verus proves that this run meets all four assumptions and applies `everyone_is_served` to it (232 verified, 0 errors). The test in it passes.

The other eight patches are faults. Verus accepts each (230 verified, 0 errors, as without a patch).
All of them lose or misplace permits after the lock was left, or call the lock's steps in a wrong way. None changes a step itself.

| patch | what goes wrong | found by a test (6 test files and the unit tests ran) |
|---|---|---|
| `poll_waiting_drops_grant` | a grant of more than 1 permit is dropped, and `Closed` returned | yes |
| `step_drops_grant` | `Acquire::step` drops a grant of more than 1 and returns an error | yes |
| `poll_forgets_waits` | who is in line already may take free permits; its place in line stays | no |
| `enqueues_twice` | the first poll enters the line twice; nobody has the second ID | yes |
| `try_new_drops` | `Permit::try_new` takes more than 1 permit, and says `NoPermits` | no |
| `split_loses` | `Permit::split` loses what it split off, and returns `None` | no |
| `look_forgets` | `available_permits` also forgets a permit | yes |
| `merge_mismatch_forgets` | `try_merge` forgets a grant of another semaphore (the trust document admits this one) | no |

Contracts that should reject them (not tried):

- `poll` and `poll_waiting`: name the step for each result. `Has(grant)`: a seen `polled` step with the caller's own `waits`,
  or a `Take` only if `waits` is `None`. `Waits(id)`: a seen step that returned this same `id`. `Closed`: a seen step that returned `Closed`, or the grant was given back.
- `Acquire::step`: an error only after `Closed`.
- `Permit::try_new`: an error only if `try_take` failed.
- `Permit::split`: with `None`, `self` has as many permits as before.
- `available_permits`: a contract cannot say "nothing else happened", so it needs a test or a sentence in the trust document.
  The same holds for a second, unused step such as in `enqueues_twice`.
