# Resource usage
(authored by agents)

Checked 2026-12-23, branch `tokio-parity`.

- building and testing
  - builds and proofs take many cores and some GB; run them with core, memory and time limits
  - put build output where it does not stress a disk, with `CARGO_TARGET_DIR`
- test servers on a shared machine
  - bind port 0, or a port just checked to be free
  - a client must stop unless the test's own server is up and has the port
    - on 2026-12-23 a check of `rumqttd` spoke to another program's broker on port 1883
  - `rumqttd.toml` has fixed ports: 1883, 1884, 8083, 9042, 3030; the pingora `server` example has
    6141 to 6145, 6148, 6150
