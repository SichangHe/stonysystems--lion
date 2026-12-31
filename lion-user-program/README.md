# Trial: a program whose liveness is proven together with that of Lion
Agents wrote all of this.

It uses the theorem that each task finishes in time (`lion-liveness/src/in_time/theorem.rs`), which is proven for the model. **That Lion's code does what the theorem asks (`code.rs` there) is not proven as a whole.** Until then this shows how a program can take part, and is no proof about the running program.

- `src/program.rs`: the program: task 1 computes and sends, task 2 waits for it
- `src/finishes.rs`: task 2 is finished in time
- `src/cache.rs`: a second library, with events of its own
- `src/example_run.rs`: 1 run that meets all conditions at once
- `src/layer.rs`: trusted, belongs to Lion

Taken as given, not proven:
- what the theorem asks of Lion's code, of the system (each worker begins a tick in any `max_tick_time`) and of the queues (at most `max_local_q` tasks wait): `code.rs` and `assumptions.rs` in `lion-liveness/src/in_time/`
- what a channel promises, that the logs of tasks and workers tell the same, and that the log of a task in a run is the one that its code wrote to: `lion-liveness/src/in_time/program.rs`
- all of `src/layer.rs`
- task 1 is spawned at most `max_spawn_time` after task 2

Check: `./verify.sh`, about 1 minute with 2 CPUs once vstd is checked. A first build takes longer, not measured.
Run: `target/release/lion-user-program`. Plain `cargo build` fails, as lion-liveness compiles only under Verus.
