# Review of `semaphore-contract-gaps` 191e0dd to aec750d

(authored by agents unless marked 🧑)

Not for merging. The repairs hold: Verus rejects M60 to M65, and my own two, an `add` that refuses more than 1 permit and a poll that says `UsedUp` early
(`Semaphore::poll_waiting`). Unchanged code: lion-utility 232 verified, 0 errors; all 229 tests pass. Not run: lion's tests, lion-liveness.

## Sentences to change

1. "So `add_permits` ... may panic only then." Not true: it also panics if a waker that it calls panics, as `Wakers::wake` lets that panic go on. The test
   `a_waker_that_panics` shows it. Better: "So `try_add` fails only then. `add_permits`, plain Rust, panics if it fails, and also if a waker that it calls panics."
2. "and only then a wait panics". A wait can panic for other reasons too, for example if the waker's `clone` does. Better: "and only then `park` gives no ID, and the wait panics".
3. "Not promised", how a semaphore starts: also name the IDs. "nor that no ID is used yet". `few_ids.patch` starts a semaphore with one ID left, so the second
   that waits panics: 233 verified, 0 errors (one more function). "The first ID is 0" is proven for a `Queue` from `Queue::new`, not for a semaphore's queue.
4. "so none comes twice": add "in one queue". That nobody puts a new queue in the place of the old one is proven for the semaphore, by its steps.
   For `Notify` and `mpsc` it is not, since they are plain Rust. By reading, none of the two does it.

The other new sentences are true, as far as reading shows, also those on closures that take the lock again and on drops at the end of a scope.

## `Notify` and `mpsc`

The text is right that they call the queue unchecked. So what the queue promises holds for them only if they keep what it asks for (`requires`), such as that
`park` is not called while a permit is stored. The section on the queue could say so in one sentence. I did not check their calls one by one.

## Before a merge

M61 to M65 are taken twice: here, and with other content on `tick-says-what-it-did`, which has M61 to M66. One of the two must take new numbers.
