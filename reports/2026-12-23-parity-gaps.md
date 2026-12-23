# Lion: three gaps to Tokio closed
(authored by agents)

We fixed a crash and a hang in Lion, and added what popular Rust packages use of Tokio and Lion did not have. Tokio is the usual library for running many concurrent tasks in Rust; Lion is our replacement for it, with machine-checked proofs of its core. The work is on the branch `parity-gaps` and not merged yet. You need to do nothing, unless you disagree with the choice in part 2.

## 1. A crash while a thread ends

Rust runs clean-up code when a thread ends. If that code started a task on Lion, the whole program was aborted. Now it works. Tokio 1.55 aborts here too, so on this point Lion now does more than Tokio.

## 2. A socket that waited for ever

A socket belongs to the runtime (the engine that runs the tasks) in which it was made. If that runtime had ended and another one then waited for data on the socket, it waited for ever. Now it gets an error.

We differ from Tokio in one point, on purpose. Tokio gives an error for every read and write after the runtime has ended. Lion gives one only where it would have to wait. So data that came before can still be read, and writes work while the system has room for them, as on Lion until now.

The strongest argument against this: a program learns later than on Tokio that the runtime is gone. I decided this alone, so please object if you prefer Tokio's rule.

## 3. What was missing

I counted instead of guessing. I searched the source code of the 400 most downloaded Rust packages that depend on Tokio. They import 216 names (types, functions, modules) from Tokio. Lion had 203 of them, and now has 213. The 3 others are imported by 1 package each. Methods are not imported, so I searched for those that we knew to be missing. A name that exists can still behave differently; the known differences are listed in `lion/TOKIO_GAPS.md`.

I added what at least 2 of the 400 packages use, and two things that only 1 uses, because the task named them: pipes between processes, and asking which user is at the other end of a local socket.

The task also named two methods or groups of methods that I left out as too rare: the counters of a runtime (`Handle::metrics`), which 1 package uses, and the rarest methods for waiting on foreign file descriptors (`*_mut` of `AsyncFd`), of which 1 package uses one.

On the way we noticed that some methods of Lion's files differed from Tokio's. `sync_all`, `sync_data`, `set_len` and `set_times` needed exclusive access to the file, so a program that shares a file between tasks could fail to compile. `metadata`, `set_permissions` and `try_clone` did not wait for a write that was still running, so a file could seem too short. All of them now behave as Tokio's.

## Also done: a review of the work-stealing branch

Another agent has added a runtime whose threads take tasks from each other to a copy of Lion (branch `everything`, not merged either). I reviewed that. One real fault came out: a program without any `unsafe` code could make two threads use the same memory at once without protection. Such a program is unlikely, but Rust must rule it out. The other agent has fixed it, and I found nothing wrong in the fix.

I also merged that branch with mine as a trial. Three files conflicted, all easy to solve, and the merged result passes the tests of the four main packages and the proofs of three of them; I did not rerun the other proofs there. It is on the branch `everything-parity-trial`, for whoever does the real merge.

## What was checked

- all tests of the four packages that I changed pass, in both build modes (debug and optimized)
- the proofs of all 9 packages that have some still pass. No proof was weakened, and nothing new has to be trusted without proof. The new functions themselves are tested, not proven
- the 20 new tests for part 3 also pass on the real Tokio
- a second agent read the changes. It found that reading a named pipe reported the end of the data before anybody had opened it for writing; that is fixed and tested
- one of my own tests failed once. The test was wrong: another test starts a process at the same time, which briefly keeps a copy of the connection open. I corrected it, and the tests then passed 200 times in a row
- with Lion in Tokio's place, 2 real packages pass their own tests (`inotify`, `netlink-sys`), and 2 more compile (`futures-buffered`, `tokio-vsock`)

## What was not checked

- speed: I did not measure it after these changes
- Miri, a tool that finds memory errors, cannot run most of the new pipe and socket tests, because it does not know the system calls. It found nothing in those it can run
- the count is a text search, so uses that are hidden in macros can be missing
- after the fault in the work-stealing branch was fixed, I read the fix; the other agent runs Miri on it

## Which added functions were tested against Tokio

The 20 tests in `lion/tests/more_of_tokio.rs` ran unchanged, except for the name of the library, on Lion and on Tokio 1.55, and pass on both. I did this by hand: the repository has no test that runs Tokio. Each function was tested on one or two types, not on every type that has it.

Tested on both:

- buffers: `try_read_buf`, `recv_buf`, `recv_buf_from`, `try_recv_buf`, `try_recv_buf_from`
- pipes: `pipe`, `open_receiver`, `open_sender`, `read_write`, `unchecked`, `from_file`, `from_owned_fd`, both also in the unchecked form, `into_blocking_fd`, `into_nonblocking_fd`, `try_read_vectored`, `try_write_vectored`, reading, writing, and the end of the data
- `AsyncFd`: `try_new`, `try_with_interest`, `register`, `register_with_interest`, `poll_read_ready`, `poll_write_ready`, `clear_ready_matching`
- when a descriptor cannot be registered: `AsyncFd` gives it back, and a pipe closes it, as its signature has no way to give it back
- files: `sync_all`, `sync_data`, `set_len`, `set_times` and `metadata` on a file that tasks share or that is still being written, `DirBuilder`
- `peer_cred`, `set_zero_linger`
- `cooperative`, `poll_proceed`, the `id` and `runtime_flavor` of a handle, `time::error::Elapsed`
- closing the input of a child process with `shutdown`

Two changes differ from Tokio on purpose, so their tests are for Lion only: starting tasks while a thread ends, and the error of a socket whose runtime has ended.
