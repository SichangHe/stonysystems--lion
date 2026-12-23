"""Longest wait of T in rounds, by where T is and how many tasks are ahead of it.

A round ends when every worker has begun a poll, or looked everywhere and found nothing, once.
"""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
sys.setrecursionlimit(10_000)

from steal_model import Policy, initial, steps, tarjan, where  # noqa: E402


def longest(p: Policy) -> dict[tuple[str, int], int]:
    everyone = (1 << p.n_workers) - 1
    ids, order, edges = {}, [], []
    for s in initial(p):
        if (s, 0) not in ids:
            ids[s, 0] = len(order)
            order.append((s, 0))
    i = 0
    while i < len(order):
        s, acted = order[i]
        out = []
        for w, t in steps(p, s):
            if t is None:
                continue
            done = acted if s.polling[w] else acted | 1 << w
            key = (t, 0 if done == everyone else done)
            if key not in ids:
                ids[key] = len(order)
                order.append(key)
            out.append((int(done == everyone), ids[key]))
        edges.append(out)
        i += 1
    comp = tarjan(edges)
    members: dict[int, list[int]] = {}
    for v, c in enumerate(comp):
        members.setdefault(c, []).append(v)
    best = [0] * len(members)
    # tarjan numbers components in reverse topological order
    for c in range(len(members)):
        for v in members[c]:
            for cost, u in edges[v]:
                assert comp[u] != c or cost == 0, "T can starve"
                if comp[u] != c:
                    best[c] = max(best[c], cost + best[comp[u]])
    r: dict[tuple[str, int], int] = {}
    for v, (s, acted) in enumerate(order):
        if acted == 0:
            at, n = where(s)
            key = ("shared" if at < 0 else "local", n)
            r[key] = max(r.get(key, 0), best[comp[v]] + 1)
    return dict(sorted(r.items()))


for p in (
    Policy("steal only, 2 workers", cap=5),
    Policy("steal only, 3 workers", cap=4, n_workers=3),
    Policy("planned Lion, 2 workers, look every 3rd", cap=4, use_shared=True, interval=3, shared_batch=True),
    Policy("planned Lion, 2 workers, look every 5th", cap=4, use_shared=True, interval=5, shared_batch=True),
    Policy("shared before every own, 2 workers", cap=4, use_shared=True, interval=2, shared_batch=True),
    Policy("looks at any time, 2 workers", cap=4, use_shared=True, interval=5, shared_batch=True, early_look=True),
    Policy("looks at any time, 3 workers", cap=3, n_workers=3, use_shared=True, interval=3, shared_batch=True, early_look=True),
    Policy("planned Lion, 3 workers, look every 3rd", cap=3, n_workers=3, use_shared=True, interval=3, shared_batch=True),
):
    print(p.name, longest(p), flush=True)
