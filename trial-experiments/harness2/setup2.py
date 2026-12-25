#!/usr/bin/env python3
"""Requests for Skytable and Pingora. Skytable: shares of reads as in YCSB's workloads A and B, popularity of keys by Zipf's law, exponent 0.99."""
import bisect, itertools, random
from pathlib import Path
D = Path("/dev/shm/lion_parity"); W = Path("/dev/shm/lion_parity_more/h2"); KEYS = 100_000
r = random.Random(1)
total = list(itertools.accumulate(1 / (i + 1) ** 0.99 for i in range(KEYS)))
order = list(range(KEYS)); r.shuffle(order)
for name, reads in [("skytable-a", 0.5), ("skytable-b", 0.95)]:
    with open(W / f"{name}.targets", "w") as f:
        for _ in range(200_000):
            f.write(f"{'r' if r.random() < reads else 'w'} user{order[bisect.bisect_left(total, r.random() * total[-1])]:012}\n")
(W / "pingora.targets").write_text((D / "sws.targets").read_text())
(W / "pingora.yaml").write_text("---\nversion: 1\nthreads: 8\n")
