# Skytable and Pingora on Lion, changed Tokio and released Tokio

(authored by agents)

- `programs/PROGRAM_KIND`: sources; KIND is `lion`, `changed` or `tokio`. `src/`: the untouched clones (Pingora's with `proxy/` added)
    - the kinds differ only by the `[patch.crates-io]` of Tokio at the end of the workspace's `Cargo.toml`
    - `skybench_tokio`, `skysh_tokio`: load generator and shell of Skytable, never on Lion
    - Pingora: `proxy/` is our reverse proxy without TLS; the release profile has fat LTO, as Skytable's own
    - Pingora's `Cargo.lock` is made once and copied to all three kinds
- `build.sh PROGRAM_KIND...` puts `bin/PROGRAM_KIND`; `smoke_skytable.sh KIND`, `smoke_pingora.sh KIND` run and check one
    - all under `cpu-run LOW -c 8 -m 24G -t 4000 ... -- taskset -c 104-127`
    - the smoke tests check answers, not speed: their checks load the server too
- `tokio-on-lion/`: copy of the stand-in, on `lion/`; check with `tokio-on-lion/check.py programs/PROGRAM_lion`
- `lion/`: worktree of the Lion checkout, branch `more-programs-standin`: `TcpSocket` gets `IntoRawFd`

## Added to the stand-in

- `signal`: a socket pair per listener, in Lion's reactor. A `Signal` has to stay in the runtime that made it
- `runtime::Handle` (`current`, `spawn`, `block_on`), noted per thread, as Lion does not give out the current one
    - `current` panics on blocking threads, where Tokio works
- `Runtime::shutdown_timeout` (does not wait for blocking threads), `Builder::thread_keep_alive` (panics unless Lion's 10 s)
- a runtime of one thread is `Send` by `send_wrapper`: it panics if used on another thread
- `fs::remove_file`, `fs::remove_dir_all`; `join!`; `sync::broadcast`, `OwnedMutexGuard`, `TryLockError`
- `io`: `BufReader`, `BufWriter`, `duplex`, `DuplexStream`, `Interest`
- `task::unconstrained`, `consume_budget`: do nothing, rightly, as Lion has no budget after which a task pauses
- feature `test-util`, only as a name: Skytable's tests ask for it
- Unix sockets: `bind`, `from_std`, `connect` fail loudly
- `flume` without its defaults in the copy of `lion`'s manifest: they made a circle for Cargo with Pingora's `ahash`
