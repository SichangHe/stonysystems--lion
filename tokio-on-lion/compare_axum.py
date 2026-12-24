#!/usr/bin/env python3
"""Starts `axum-pg-pool` on Tokio, then on Lion, asks both the same, and prints each difference.

`compare_axum.py BINARY_ON_TOKIO BINARY_ON_LION DIR_OF_POSTGRES`, while `postgres.py run DIR_OF_POSTGRES` runs. Then prints
which worker of Lion watches which sockets under load, if `wrk` is there.
The app always takes port 8000, and shares it without an error if another one has it. So only one may run at a time.
"""

import hashlib
import json
import os
import re
import shutil
import socket
import subprocess
import sys
import tempfile
import time
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

PORT = 8000
PSQL = "/usr/lib/postgresql/17/bin/psql"
TIMEOUT_S = 20
N_WORKERS = 4
VARIES = {"date", "content-length"}


def listens() -> bool:
    with socket.socket() as s:
        return s.connect_ex(("127.0.0.1", PORT)) == 0


class App:
    def __init__(self, binary: str, env: dict[str, str]):
        if listens():
            raise SystemExit(f"something else listens on port {PORT}")
        self.log = tempfile.TemporaryFile()
        limit = {name: value for name, value in os.environ.items() if name == "LION_STEAL_LIMIT"}
        env = {**env, **limit, "TOKIO_WORKER_THREADS": str(N_WORKERS)}
        self.process = subprocess.Popen([binary], env=env, stdout=self.log, stderr=self.log, cwd="/")

    def __enter__(self) -> "App":
        end = time.monotonic() + TIMEOUT_S
        while not listens():
            if time.monotonic() > end or self.process.poll() is not None:
                raise SystemExit(f"no start: {self.output()}")
            time.sleep(0.02)
        return self

    def __exit__(self, *_: object) -> None:
        self.process.kill()
        self.process.wait()

    def output(self) -> str:
        self.log.seek(0)
        return self.log.read().decode(errors="replace")


def connect() -> socket.socket:
    return socket.create_connection(("127.0.0.1", PORT), TIMEOUT_S)


def ask(data: bytes) -> bytes:
    with connect() as connection:
        connection.sendall(data)
        return b"".join(iter(lambda: connection.recv(1 << 16), b""))


def request(path: str, method: str = "GET", close: bool = True) -> bytes:
    return f"{method} {path} HTTP/1.1\r\nHost: localhost\r\n{'Connection: close' if close else 'A: b'}\r\n\r\n".encode()


def split(data: bytes) -> list[tuple[str, list[tuple[str, str]], bytes]]:
    """Status, sorted headers and body of each answer. Raises if one is cut off."""
    answers = []
    while data:
        head, data = data.split(b"\r\n\r\n", 1)
        status, *lines = head.decode().split("\r\n")
        headers = sorted((line.partition(":")[0].lower(), line.partition(":")[2].strip()) for line in lines)
        n = int(dict(headers).get("content-length", 0))
        if len(data) < n and data:
            raise ValueError(f"cut off: {len(data)} of {n}")
        body, data = data[:n], data[n:]
        answers.append((status, [h for h in headers if h[0] not in VARIES], body))
    return answers


class Table(dict[int, int]):
    """The rows of `world`. Which ones the app reads is random, so an answer counts as what is the same for all."""

    def plain(self, data: bytes) -> object:
        return [(status, headers, self.body(body)) for status, headers, body in split(data)]

    def body(self, body: bytes) -> object:
        try:
            found = json.loads(body)
        except ValueError:
            return len(body), hashlib.sha256(body).hexdigest()
        rows = found if isinstance(found, list) else [found]
        right = all(list(row) == ["id", "randomNumber"] and self.get(row["id"]) == row["randomNumber"] for row in rows)
        return type(found).__name__, len(rows), "right" if right else f"wrong rows: {found}"


REQUESTS = {
    **{path: request(path) for path in ("/db", "/fortunes", "/none", "/", "/queries", *(
        f"/queries?q={q}" for q in ("1", "5", "20", "500", "501", "0", "-1", "abc", "")))},
    "head": request("/db", method="HEAD"),
    "post": request("/db", method="POST"),
    "bad request": b"nonsense\r\n\r\n",
}


def psql(env: dict[str, str], sql: str) -> list[str]:
    command = [PSQL, "-At", "-F", " ", env["POSTGRES_URL"], "-c", sql]
    return subprocess.run(command, check=True, capture_output=True, text=True).stdout.split("\n")[:-1]


def many(table: Table, n_clients: int, n: int) -> object:
    """More clients than connections to the database, so that some wait for one."""
    paths = ["/db", "/queries?q=20", "/fortunes"]
    with ThreadPoolExecutor(n_clients) as pool:
        plain = pool.map(lambda i: (paths[i % 3], repr(table.plain(ask(request(paths[i % 3]))))), range(n))
        return sorted(Counter(plain).items())


def pipelined(table: Table) -> object:
    paths = ["/queries?q=20", "/db", "/fortunes"] * 20
    return table.plain(ask(b"".join(request(p, close=False) for p in paths) + request("/queries?q=3")))


def clients_leave(table: Table) -> object:
    for _ in range(100):
        with connect() as connection:
            connection.sendall(request("/queries?q=500", close=False))
    return table.plain(ask(request("/db")))


def database_drops(table: Table, env: dict[str, str]) -> object:
    """All connections of the pool end while they are idle."""
    time.sleep(0.2)
    n = len(psql(env, "SELECT pg_terminate_backend(pid) FROM pg_stat_activity WHERE backend_type = 'client backend' AND pid != pg_backend_pid()"))
    time.sleep(0.2)
    return 0 < n <= 56, many(table, 32, 300)


def answers(binary: str, env: dict[str, str], table: Table) -> dict[str, object]:
    with App(binary, env) as app:
        found: dict[str, object] = {name: table.plain(ask(data)) for name, data in REQUESTS.items()}
        found["many"] = many(table, 128, 3000)
        found["pipelined"] = pipelined(table)
        found["clients leave"] = clients_leave(table)
        found["database drops"] = database_drops(table, env)
        found["log"] = [line for line in app.output().splitlines() if not line.startswith("tokio-on-lion:")]
    with App(binary, {**env, "POSTGRES_URL": "postgres://nobody:none@127.0.0.1:1/none"}):
        found["no database"] = table.plain(ask(request("/db")))
    return found


def watched(app: App, database_port: int) -> list[tuple[int, int]]:
    """For each epoll of the app that watches connections: how many of clients, and how many to the database."""
    proc = Path(f"/proc/{app.process.pid}")
    remote = {}
    for line in (proc / "net" / "tcp").read_text().splitlines()[1:]:
        fields = line.split()
        remote[f"socket:[{fields[9]}]"] = tuple(int(end.split(":")[1], 16) for end in fields[1:3])
    links = {int(fd.name): os.readlink(fd) for fd in (proc / "fd").iterdir()}
    found = {}  # By what it watches, as Lion has two descriptors for each epoll.
    for epoll in sorted(fd for fd, link in links.items() if link == "anon_inode:[eventpoll]"):
        info = (proc / "fdinfo" / str(epoll)).read_text()
        sockets = frozenset(links[fd] for fd in map(int, re.findall(r"tfd:\s*(\d+)", info)) if links.get(fd) in remote)
        ends = [remote[socket] for socket in sockets]
        n_clients = sum(local == PORT and far != 0 for local, far in ends)
        found[sockets] = (n_clients, sum(far == database_port for _, far in ends))
    return [pair for pair in found.values() if pair != (0, 0)]


def spread(binary: str, env: dict[str, str]) -> None:
    """Each line is a new start."""
    if not shutil.which("wrk"):
        return print("no `wrk`: no look at the workers")
    port = int(env["POSTGRES_URL"].rpartition(":")[2].partition("/")[0])
    print("(connections of clients, to the database) of each worker")
    for path, n_clients in [("/db", 16), ("/db", 64), ("/db", 256), ("/queries?q=20", 64), ("/fortunes", 64)] * 2:
        with App(binary, env) as app:
            command = ["wrk", "-t4", f"-c{n_clients}", "-d2", f"http://127.0.0.1:{PORT}{path}"]
            load = subprocess.Popen(command, stdout=subprocess.PIPE, text=True)
            time.sleep(1.5)
            print(path, n_clients, sorted(watched(app, port)))
            load.communicate()


def main() -> int:
    on_tokio, on_lion, root = sys.argv[1], sys.argv[2], Path(sys.argv[3])
    env = dict(line.split("=", 1) for line in (root / "env").read_text().splitlines())
    table = Table(tuple(map(int, row.split())) for row in psql(env, "SELECT id, randomnumber FROM world"))
    tokio, lion = answers(on_tokio, env, table), answers(on_lion, env, table)
    differ = [name for name in tokio if tokio[name] != lion[name]]
    for name in differ:
        print(f"## {name}\ntokio: {tokio[name]}\nlion:  {lion[name]}")
    wrong = [name for name in tokio if "wrong rows" in repr(tokio[name]) + repr(lion[name])]
    print(f"{len(tokio) - len(differ)} of {len(tokio)} are the same; wrong rows in: {wrong or 'none'}")
    spread(on_lion, env)
    return len(differ) + len(wrong)


if __name__ == "__main__":
    sys.exit(min(main(), 100))
