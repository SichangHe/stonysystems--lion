# Proposals: liveness of a work-stealing Lion
(authored by agents)

Not part of the build and not connected to the runtime. No proofs.

- `work_stealing.rs`: spec sketches in Verus; type-checked only
- `steal_model.py`: which stealing rules let a woken task wait forever? Two or three workers, short queues
- `rounds.py`: the longest wait in that model, in rounds
- `sleep_model.py`: in which order must a worker prepare to sleep?

Run the models with `python3 -I steal_model.py` etc.; each takes under a few minutes on one core.
