#!/usr/bin/env python3
"""Starts static-web-server on Tokio and on Lion, asks both the same, and prints each difference. The names of threads differ.

`compare_sws.py BINARY_ON_TOKIO BINARY_ON_LION SOURCE_OF_SWS`. Needs `curl` with HTTP/2. Listens on 127.0.0.1 only.
"""

import gzip
import hashlib
import os
import re
import signal
import socket
import subprocess
import sys
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

N_WORKERS = 4
BIG = 40_000_000
TIMEOUT_S = 20
VARIES = {b"date"}
# In an order that the server draws at each start.
SETS = {b"access-control-allow-methods", b"access-control-allow-headers", b"access-control-expose-headers"}


def free_port() -> int:
    with socket.socket() as s:
        s.bind(("127.0.0.1", 0))
        return s.getsockname()[1]


class Server:
    def __init__(self, binary: str, root: Path, *args: str):
        self.command = [binary, "-a", "127.0.0.1", "-d", str(root), "-g", "info", "--threads-multiplier", "1",
                        "--page404", str(root / "404.html"), *args]
        self.start()

    def start(self) -> None:
        self.port = free_port()
        self.log = tempfile.TemporaryFile()
        env = {name: value for name, value in os.environ.items() if name in ("PATH", "LION_STEAL_LIMIT")}
        self.process = subprocess.Popen([*self.command, "-p", str(self.port)], stdout=self.log, stderr=self.log, env=env)

    def __enter__(self):
        end = time.monotonic() + TIMEOUT_S
        while time.monotonic() < end:
            if "listening on" in self.output():  # not a connection: another server may have taken the port
                return self
            if self.process.poll() is not None:
                if "Address already in use" not in self.output():
                    break
                self.start()
            time.sleep(0.02)
        raise RuntimeError(f"no start: {self.output()}")

    def __exit__(self, *_):
        self.process.kill()
        self.process.wait()

    def output(self) -> str:
        self.log.seek(0)
        return self.log.read().decode(errors="replace")

    def connect(self) -> socket.socket:
        return socket.create_connection(("127.0.0.1", self.port), TIMEOUT_S)

    def catches(self, sig: signal.Signals) -> bool:
        status = Path(f"/proc/{self.process.pid}/status").read_text()
        return bool(int(re.search(r"SigCgt:\s*(\w+)", status)[1], 16) >> (sig - 1) & 1)

    def threads(self) -> dict[str, int]:
        names = [p.read_text().strip() for p in Path(f"/proc/{self.process.pid}/task").glob("*/comm")]
        return {name: names.count(name) for name in sorted(set(names))}


def answers(connection: socket.socket, requests: bytes) -> bytes:
    """All until the server closes. The last request has to ask for that."""
    connection.sendall(requests)
    return b"".join(iter(lambda: connection.recv(1 << 16), b""))


def request(path: str, *headers: str, method: str = "GET", close: bool = True) -> bytes:
    lines = [f"{method} {path} HTTP/1.1", "Host: localhost", *headers, *(["Connection: close"] if close else [])]
    return "\r\n".join(lines + ["", ""]).encode()


def plain(answer: bytes) -> object:
    """Status, sorted headers, and the hash of the body, without what may vary. An archive is unpacked."""
    head, _, body = answer.partition(b"\r\n\r\n")
    status, *headers = head.split(b"\r\n")
    fields = sorted((h.partition(b":")[0].lower(), h.partition(b":")[2].strip()) for h in headers)
    fields = [(k, b", ".join(sorted(v.split(b", "))) if k in SETS else v) for k, v in fields]
    if (b"transfer-encoding", b"chunked") in fields:
        body = unchunk(body)
    if (b"content-type", b"application/gzip") in fields and body:
        body = gzip.decompress(body)
    return status, [f for f in fields if f[0] not in VARIES], len(body), hashlib.sha256(body).hexdigest()


def unchunk(body: bytes) -> bytes:
    """Raises if the last chunk is missing."""
    parts = []
    while True:
        size, body = body.split(b"\r\n", 1)
        n = int(size, 16)
        if n == 0:
            return b"".join(parts)
        parts.append(body[:n])
        body = body[n + 2:]


REQUESTS = {
    "index": request("/"),
    "file": request("/assets/main.js"),
    "big file": request("/big.bin"),
    "head": request("/big.bin", method="HEAD"),
    "options": request("/", method="OPTIONS"),
    "post": request("/", "Content-Length: 0", method="POST"),
    "range": request("/big.bin", "Range: bytes=1000-2000000"),
    "last bytes": request("/big.bin", "Range: bytes=-77"),
    "bad range": request("/big.bin", "Range: bytes=900000000-"),
    "gzip": request("/text.txt", "Accept-Encoding: gzip"),
    "brotli": request("/text.txt", "Accept-Encoding: br"),
    "zstd": request("/text.txt", "Accept-Encoding: zstd"),
    "deflate": request("/text.txt", "Accept-Encoding: deflate"),
    "missing": request("/none"),
    "outside": request("/../../etc/hostname"),
    "listing": request("/many/?sort=1"),
    "listing in json": request("/many/?sort=1", "Accept: application/json"),
    "archive": request("/many/?download"),
    "archive, head": request("/many/?download", method="HEAD"),
    "cors": request("/", "Origin: http://a.example"),
    "bad request": b"nonsense\r\n\r\n",
    "expects": request("/", "Expect: 100-continue"),
    "http/1.0": b"GET /assets/main.js HTTP/1.0\r\n\r\n",
}


def many_at_once(server: Server) -> object:
    with ThreadPoolExecutor(32) as pool:
        texts = pool.map(lambda _: plain(answers(server.connect(), REQUESTS["gzip"])), range(1000))
        return sorted({repr(text) for text in texts})


def pipelined(server: Server) -> object:
    requests = [request("/assets/main.js", close=False)] * 50 + [request("/text.txt")]
    answer = answers(server.connect(), b"".join(requests))
    return answer.count(b"HTTP/1.1 200 OK"), len(answer)


def slow_reader(server: Server) -> object:
    """Others are served while one connection for each worker stands still."""
    slow = [server.connect() for _ in range(2 * N_WORKERS)]
    for connection in slow:
        connection.sendall(REQUESTS["big file"])
    others = [plain(answers(server.connect(), REQUESTS["file"])) for _ in range(20)]
    rest = [plain(b"".join(iter(lambda: c.recv(1 << 20), b""))) for c in slow]
    return others, rest


def client_leaves(server: Server) -> object:
    for _ in range(50):
        connection = server.connect()
        connection.sendall(REQUESTS["big file"])
        connection.recv(1000)
        connection.close()
    return plain(answers(server.connect(), REQUESTS["file"]))


def curl(server: Server, *args: str, path: str = "/big.bin") -> object:
    url = f"https://localhost:{server.port}{path}"
    command = ["curl", "-sk", "--noproxy", "*", "--max-time", str(TIMEOUT_S), "--resolve",
               f"localhost:{server.port}:127.0.0.1", *args]
    out = subprocess.run([*command, "-w", "\n%{http_code} %{http_version}", url], capture_output=True)
    body, _, code = out.stdout.rpartition(b"\n")
    return out.returncode, code, len(body), hashlib.sha256(body).hexdigest()


def tls(server: Server) -> object:
    with ThreadPoolExecutor(8) as pool:
        both = [("--http2",), ("--http1.1",)] * 8
        return list(pool.map(lambda args: curl(server, *args), both)), curl(server, "--http2", path="/none")


def ends(binary: str, root: Path, sig: signal.Signals, grace: int) -> object:
    """How the server ends while one client reads a big file. The code, what the client got, and what it logs."""
    with Server(binary, root, "--grace-period", str(grace)) as server:
        while not server.catches(signal.SIGHUP):  # it listens before that
            time.sleep(0.001)
        server.process.send_signal(signal.SIGHUP)
        after_hangup = plain(answers(server.connect(), REQUESTS["file"]))
        connection = server.connect()
        connection.sendall(REQUESTS["big file"])
        got = connection.recv(1000)
        start = time.monotonic()
        server.process.send_signal(sig)
        time.sleep(0.3)
        got += b"".join(iter(lambda: connection.recv(1 << 20), b""))
        code = server.process.wait(TIMEOUT_S)
        has_waited = time.monotonic() - start >= grace
        log = [line for line in re.findall(r"INFO [\w:]+: (.*)", server.output()) if re.search("signal|grace", line)]
        return after_hangup, code, plain(got), has_waited, log


def make_root(source: Path, root: Path) -> None:
    subprocess.run(["cp", "-r", str(source / "docker" / "public") + "/.", str(root)], check=True)
    (root / "assets").mkdir(exist_ok=True)
    (root / "assets" / "main.js").write_text("let a = 1;\n" * 200)
    (root / "404.html").write_text("missing")
    (root / "text.txt").write_text("".join(f"line {i * i}\n" for i in range(50_000)))
    (root / "big.bin").write_bytes(hashlib.shake_256(b"big").digest(BIG))
    for i in range(100):  # more than are read at once
        path = root / "many" / f"d{i % 7}" / f"{i}.txt"
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(str(i) * 1000)
        (root / "many" / f"{i}.txt").write_text(str(i))


def all_of(binary: str, source: Path, root: Path) -> dict[str, object]:
    """For one server, by name."""
    found = {}
    options = ("--directory-listing", "true", "--directory-listing-format", "html", "--directory-listing-download=targz",
               "--cors-allow-origins", "http://a.example", "--max-blocking-threads", "512")
    with Server(binary, root, *options) as server:
        for name, data in REQUESTS.items():
            found[name] = plain(answers(server.connect(), data))
        for check in (many_at_once, pipelined, slow_reader, client_leaves):
            found[check.__name__] = check(server)
        found["threads"] = server.threads()
    keys = source / "tests" / "tls"
    options = ("--http2", "true", "--http2-tls-cert", str(keys / "local.dev_cert.sec1_ec.pem"), "--http2-tls-key",
               str(keys / "local.dev_key.sec1_ec.pem"))
    with Server(binary, root, *options) as server:
        found["tls"] = tls(server)
    cases = [(signal.SIGTERM, 0), (signal.SIGINT, 0), (signal.SIGQUIT, 0), (signal.SIGTERM, 2)]
    with ThreadPoolExecutor(len(cases)) as pool:
        for case, end in zip(cases, pool.map(lambda case: ends(binary, root, *case), cases)):
            found[f"{case[0].name}, grace {case[1]} s"] = end
    return found


def main() -> int:
    on_tokio, on_lion, source = sys.argv[1], sys.argv[2], Path(sys.argv[3])
    with tempfile.TemporaryDirectory() as root:
        make_root(source, Path(root))
        with ThreadPoolExecutor(2) as pool:
            tokio, lion = pool.map(lambda binary: all_of(binary, source, Path(root)), (on_tokio, on_lion))
    differ = [name for name in tokio if tokio[name] != lion[name]]
    for name in differ:
        print(f"## {name}\ntokio: {tokio[name]}\nlion:  {lion[name]}")
    print(f"{len(tokio) - len(differ)} of {len(tokio)} are the same")
    return len(differ)


if __name__ == "__main__":
    sys.exit(min(main(), 100))
