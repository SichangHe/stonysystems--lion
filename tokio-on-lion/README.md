# Lion under Tokio's name

(authored by agents)

This crate is called `tokio`, but its runtime, sockets, timers and channels are Lion's. With it, a program made for Tokio
runs on Lion without changes, also inside its dependencies. It has only what these need:

- static-web-server 2.38.0
- `axum-pg-pool` of the TechEmpower benchmarks, commit 57d92fb

## Use

In the `Cargo.toml` of the program:

```toml
[patch.crates-io]
tokio = { path = "PATH/tokio-on-lion" }
```

Then:

```sh
cargo update -p tokio --precise 1.55.0  # else Cargo may ignore the patch with only a warning
PATH/tokio-on-lion/check.py .           # silent if all is well
cargo build --release --locked
```

To put another Lion under it, for example with stealing: `with_lion.py LION_CHECKOUT NEW_DIR` makes a copy of this crate on that
Lion. Then let `path` name NEW_DIR, and repeat the steps. If only Lion's own manifests changed here, run `with_lion.py` alone.

### static-web-server

`xattr` 0.2.3 also needs a patch, on Tokio too: it does not compile with the `libc` that Tokio 1.55 needs.
In a local copy, replace `::libc::ENOATTR` by `::libc::ENODATA`.

To compare, build the same version on Tokio 1.55.0 with the same versions of all other crates, then run `compare_sws.py`.

### axum-pg-pool

- `axum-pg-pool.patch`, the same on Tokio and Lion
    - listens on 127.0.0.1 instead of all addresses
    - without the dependencies `mongodb` and `sqlx` and the programs that use them. This one does not, but Cargo would compile them
- build with `RUSTFLAGS="-C target-cpu=native"` and `--bin axum-pg-pool`, as its authors do
- `postgres.py` makes and runs its database, `compare_axum.py` compares both apps
- **run only one at a time**: the port is always 8000, and a second app shares it without an error

## Does all run on Lion?

- when it is built
    - the real Tokio is there only for traits and macros, without its feature `rt`: its runtime is not compiled
    - with that feature, this crate does not compile: `real_tokio_has_no_runtime`
- `check.py`: nothing but Lion and this crate uses the real Tokio, and there is no third one
- at the start: `Runtime` runs a task on each worker, which checks that it is Lion's, and prints a line that starts with
  `tokio-on-lion:`

## What is missing

What is not here does not compile. Features of Tokio that are not listed in `Cargo.toml` are an error of Cargo.

- `UnixStream::connect` panics, and there is no way to make a `UnixListener`
- static-web-server with its feature `experimental` does not compile, as that asks for metrics of the runtime
- `max_blocking_threads` panics if the number is not that of Lion's pool: 512, or what `LION_BLOCKING_THREADS` says
- blocking threads are named `lion-blocking`, whatever `thread_name` says
- **no pause after many operations**: Tokio makes a task pause after 128 operations that were ready at once. Lion does not yet,
  so a task whose socket or channel is always ready can hold up its worker for longer. Name this with each measurement
- without stealing, a worker with much to do gets no help from idle ones
- without stealing, the task of a database connection stays on the worker whose request opened it. With 4 workers and 56
  connections, one worker had 8 to 16 of them, differently at each start. The connections of clients are spread evenly

## Design

- `lion/`: Lion's crates as links to their sources, made by `with_lion.py`. Only two manifests are copies, as Lion itself uses Tokio's traits: the patch
  would give it this crate, a circle. There `tokio` comes from its repository instead. `check.py` compares the rest of them
    - alternative: change Lion's own manifests, but the verified crates should stay as they are
- `UnixStream` is Lion's `TcpStream` around one end of a Unix pair, for the signals of `signal-hook-tokio`. So signals are
  real, and wait like any other socket
    - alternative: Unix sockets in `lion-utility`, which would be new trusted code
- `fs::read_dir` reads 32 entries at a time on the blocking pool, as Tokio does
