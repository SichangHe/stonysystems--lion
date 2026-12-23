# Lion: the smaller gaps to Tokio
(authored by agents)

Lion now has nearly all functions of Tokio 1.55, not counting those that Tokio calls unstable; four options of a runtime and four counters are left out on purpose. I compared lists of names by hand, so one may have slipped through. Tokio is the usual library for running many concurrent tasks in Rust; Lion is our replacement for it, with machine-checked proofs of its core. The work is on the branch `everything`. You need to do nothing.

## Fixed

- If the system refused to forget a socket that was closed, Lion kept the socket's memory for ever. Now the memory goes when the runtime does. `into_std`, which turns a socket into one of Rust's standard library, returns that error, as in Tokio. A socket that is just dropped still reports nothing: a destructor has nobody to tell.
- If the next timer was more than 24.8 days away, a thread could have waited for ever, but only with an older version of a library that Lion builds on (`mio`, which talks to the system). We build with a newer one, where this cannot happen, but Lion's settings allowed the old one too. Now both are safe. I found this by reading and did not reproduce it.
- If one computer refuses a UDP message ("nobody listens here"), a program that waited for an answer waited for ever on Lion. Now it gets the error, as in Tokio. This fault was older than this work.
- A value sent on a `broadcast` channel stayed in memory until a later value took its place. Now it goes once all receivers have seen it, as in Tokio.

## Added

- `LocalRuntime`: a runtime for tasks that must stay on one thread
- `Handle::metrics`: the number of worker threads and of unfinished tasks, before, only the owner of the runtime could ask; also a name that one can give a runtime
- `AsyncFd`: the methods that give the caller exclusive (`&mut`) access to a file descriptor that Lion did not open
- `UnixSocket`, and Unix sockets with an abstract address instead of a path
- UDP: looking at the next message, or only at its sender, without taking it
- options of sockets: type of service, traffic class, network interface, quick acknowledgements
- files: setting the largest buffer, and the time of the last change
- processes: `Command::spawn_with`, which Tokio calls unstable; one popular package uses it

## Left out

- `on_thread_park`, `on_thread_unpark`, `global_queue_interval`, `max_io_events_per_tick`, and four counters: `global_queue_depth`, `worker_park_count`, `worker_park_unpark_count`, `worker_total_busy_duration`. They belong to how a thread falls asleep and takes tasks. That code is being changed now by others.
- `time::error::Error`: Tokio has the type, but none of its stable functions returns it.
- No fix for programs that hang on Lion and not on Tokio because a thread blocks; `lion/tests/known_hangs.rs` has examples.

The list of all known differences is `lion/TOKIO_GAPS.md`.

## Proofs and trust

No proof was weakened, and one item fewer is trusted without proof: a conversion of durations that nobody used is deleted. The new functions are ordinary Rust in parts of Lion that are trusted as a whole. They are tested, not proven, so these parts have grown.

## What was checked

- all tests of the packages that changed (`lion`, `lion-utility`, `lion-reactor`, `lion-executor`, `lion-macro`) pass, in debug and release builds; `lion-macro` only in debug. The proofs of `lion-utility`, `lion-reactor` and `lion-executor` pass
- 16 new tests run on both Lion and Tokio 1.55, and pass on both. `spawn_with` was tested on Lion only.
- two threads that use one UDP socket: a new test, which found no fault
- Miri, a tool that finds memory errors, found none in the new tests that I ran under it: `broadcast`, `LocalRuntime`, `AsyncFd`, the counters
- a second agent read the changes and found two small faults, both fixed: a copied file handle forgot its largest buffer, and `LocalRuntime` could not be used in one place where Tokio's can
- a third agent compared the additions with Tokio's code. It ran 2.9 million random `broadcast` operations on Lion and Tokio, with the same results. It found six differences; all are fixed. The worst: the refused UDP message above, two ways in which a value that panics when dropped could stop a program or leave a sender waiting, and tasks that did not compile with some descriptors
- one new test sometimes failed, on Tokio too: another test starts a process, which briefly holds a copy of the test's socket. I corrected the test, which then passed 1800 times on Lion and 600 times on Tokio.

## What was not checked

- speed
- the new socket functions under Miri, which does not know their system calls
- binding a socket to a network interface that exists: only the error for one that does not
