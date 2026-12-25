#!/usr/bin/env python3
"""Puts the files and the lists of requests into memory. Pages of Rust's documentation; popularity as Zipf's law."""
import random, shutil, subprocess, sys
from pathlib import Path
X = Path("/ssd1/sichangheagent/lion_parity_exp"); D = Path("/dev/shm/lion_parity"); S = Path(sys.argv[1]); EXPONENT = 0.8
site = D / "site"
if not site.exists():
    site.mkdir()
    for part in ["book", "reference", "nomicon", "rust-by-example", "cargo", "edition-guide", "static.files", "std/collections", "std/vec", "std/string", "std/sync", "std/io", "std/net", "std/option", "std/result", "std/iter", "std/primitive.str.html", "std/index.html", "std/all.html"]:
        a, b = S / part, site / part
        if not a.exists(): print("missing", part); continue
        b.parent.mkdir(parents=True, exist_ok=True)
        shutil.copytree(a, b, dirs_exist_ok=True) if a.is_dir() else shutil.copy(a, b)
r = random.Random(1)
files = sorted(p for p in site.rglob("*") if p.is_file() and p.suffix in {".html", ".js", ".css", ".svg"} and " " not in str(p))
r.shuffle(files)
chosen = r.choices(files, weights=[1 / (i + 1) ** EXPONENT for i in range(len(files))], k=200_000)
(D / "sws.targets").write_text("".join(f"/{p.relative_to(site)}\n" for p in chosen))
sizes = sorted(p.stat().st_size for p in chosen); q = lambda f: sizes[int(len(sizes) * f)]
print(len(files), "files,", sum(p.stat().st_size for p in files) >> 20, "MB; size of a request p50/p90/p99/max:", q(.5), q(.9), q(.99), sizes[-1])
(D / "axum.targets").write_text("/db\n/queries?q=20\n/fortunes\n")
if not (D / "pg").exists():
    subprocess.run([sys.executable, X / "standin_src/tokio-on-lion/postgres.py", "init", D / "pg"], check=True)
