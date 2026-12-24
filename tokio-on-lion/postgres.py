#!/usr/bin/env python3
"""A PostgreSQL only for `axum-pg-pool`, on 127.0.0.1, with all its data in memory.

`postgres.py init DIR` makes DIR, which has to be in /dev/shm, with the tables of the TechEmpower benchmarks.
`postgres.py run DIR` runs it until it gets SIGINT or SIGTERM. Wrap this in `taskset`, to give it CPUs of its own.
`DIR/env` has the settings of the app, with a password that `init` makes. Delete DIR at the end.
"""

import os
import secrets
import socket
import subprocess
import sys
from pathlib import Path

BIN = Path("/usr/lib/postgresql/17/bin")
USER, DATABASE = "axum_bench", "hello_world"
N_POOL = 56
# Those of the benchmarks at commit 57d92fb, but for the addresses, the limits, and `pg_stat_statements`, which only costs time.
SETTINGS = {
    "listen_addresses": "127.0.0.1", "max_connections": N_POOL + 14, "ssl": "off", "shared_buffers": "256MB", "work_mem": "64MB",
    "maintenance_work_mem": "512MB", "wal_level": "minimal", "synchronous_commit": "off", "max_wal_senders": 0,
    "checkpoint_completion_target": 0.9, "random_page_cost": 2, "effective_cache_size": "8GB",
    "track_activity_query_size": 2048, "max_pred_locks_per_transaction": 256,
    "fsync": "off", "autovacuum": "off", "max_wal_size": "256MB", "log_line_prefix": "%t ",
}
FORTUNES = [
    "fortune: No such file or directory", "A computer scientist is someone who fixes things that aren't broken.",
    "After enough decimal places, nobody gives a damn.", "A bad random number generator: 1, 1, 1, 1, 1, 4.33e+67, 1, 1, 1",
    "A computer program does what you tell it to do, not what you want it to do.",
    "Emacs is a nice operating system, but I prefer UNIX. — Tom Christaensen", "Any program that runs right is obsolete.",
    "A list is only as strong as its weakest link. — Donald Knuth", "Feature: A bug with seniority.",
    "Computers make very fast, very accurate mistakes.",
    '<script>alert("This should not be displayed in a browser alert box.");</script>', "フレームワークのベンチマーク",
]


def tables() -> str:
    rows = ", ".join("({}, '{}')".format(i, text.replace("'", "''")) for i, text in enumerate(FORTUNES, 1))
    return f"""
SELECT setseed(0.5);
CREATE TABLE world (id integer PRIMARY KEY, randomnumber integer NOT NULL DEFAULT 0);
INSERT INTO world SELECT id, least(floor(random() * 10000 + 1), 10000) FROM generate_series(1, 10000) AS x(id);
CREATE TABLE fortune (id integer PRIMARY KEY, message varchar(2048) NOT NULL);
INSERT INTO fortune VALUES {rows};
"""


def init(root: Path) -> None:
    if root.resolve().parts[:3] != ("/", "dev", "shm"):
        raise SystemExit(f"{root} is not in memory")
    root.mkdir(mode=0o700)
    data, password, password_file = root / "data", secrets.token_hex(16), root / "password"
    password_file.touch(mode=0o600)
    password_file.write_text(password)
    subprocess.run([BIN / "initdb", "-D", data, "-U", USER, "--pwfile", password_file, "--auth", "scram-sha-256", "--no-sync",
                    "--encoding", "UTF8", "--locale", "C.UTF-8"], check=True, stdout=subprocess.DEVNULL)
    with socket.socket() as free:
        free.bind(("127.0.0.1", 0))
        port = free.getsockname()[1]
    settings = {"port": port, "unix_socket_directories": root.resolve(), **SETTINGS}
    with open(data / "postgresql.conf", "a") as file:
        file.writelines(f"{name} = '{value}'\n" for name, value in settings.items())
    # No server runs yet, so this needs no password.
    single = [BIN / "postgres", "--single", "-j", "-D", data]
    subprocess.run([*single, "postgres"], input=f"CREATE DATABASE {DATABASE};\n\n", text=True, check=True, stdout=subprocess.DEVNULL)
    # It takes a command up to an empty line.
    # `-j`: a command ends with `;` and an empty line.
    subprocess.run([*single, DATABASE], input=tables().replace(";\n", ";\n\n"), text=True, check=True, stdout=subprocess.DEVNULL)
    env = root / "env"
    env.touch(mode=0o600)
    env.write_text(f"POSTGRES_URL=postgres://{USER}:{password}@127.0.0.1:{port}/{DATABASE}\nPOSTGRES_MAX_POOL_SIZE={N_POOL}\n")


if __name__ == "__main__":
    command, root = sys.argv[1], Path(sys.argv[2])
    if command == "init":
        init(root)
    elif command == "run":
        os.execv(BIN / "postgres", [str(BIN / "postgres"), "-D", str(root.resolve() / "data")])
    else:
        raise SystemExit(__doc__)
