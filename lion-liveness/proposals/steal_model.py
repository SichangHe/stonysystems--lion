"""Small model of work stealing: can a woken task T wait forever although every worker keeps going?

State: each worker's queue (T, O = waiting since before T, Y = arrived later), whether it is
polling, polls since its last look at the shared queue; the shared queue. A step is one worker
finishing a poll and choosing its next one, or stealing, or finding nothing. During a poll the
polled task may push new tasks, up to queue length `cap` (the environment is an adversary).
T can wait forever iff a reachable strongly connected component without a poll of T contains a
step of every worker (then the OS is fair and T still starves).
"""

from __future__ import annotations

import sys
from dataclasses import dataclass
from itertools import product
from typing import NamedTuple


class St(NamedTuple):
    qs: tuple[str, ...]
    polling: tuple[bool, ...]
    looks: tuple[int, ...]
    lifo: tuple[int, ...]
    shared: str


@dataclass(frozen=True)
class Policy:
    name: str
    n_workers: int = 2
    cap: int = 4
    first: str = "front"  # which stolen task the thief starts: front, back, none
    batch: str = "half"  # half (rounded up), one_back, any_front
    busy_thief: str = "no"  # may a thief with a non-empty queue steal: no, append, merge
    lifo_cap: int = 0  # polls in a row from a LIFO slot; 99 = no limit
    interval: int = 0  # look at the shared queue every n-th poll; 0 = only when empty
    early_look: bool = False  # may look sooner too, but never takes 2 shared tasks in a row
    overflow: str = "none"  # none, new, front_half, back_half
    use_shared: bool = False
    shared_batch: bool = False  # with an empty queue, take a batch of the shared one


MAX_LIFO_STATE = 3


def batches(p: Policy, q: str):
    """Yields (stolen, rest)."""
    if not q:
        return
    n = len(q) - len(q) // 2
    if p.batch == "half":
        yield q[:n], q[n:]
    elif p.batch == "one_back":
        yield q[-1], q[:-1]
    else:
        for k in range(1, len(q) + 1):
            yield q[:k], q[k:]


def arrivals(p: Policy, s: St, w: int):
    """The polled task pushes 0 to 2 new tasks before its poll ends."""
    yield s
    for _ in range(2):
        q, sh = s.qs[w], s.shared
        if len(q) < p.cap:
            q += "Y"
        elif p.overflow == "new" and len(sh) < p.cap:
            sh += "Y"
        elif p.overflow == "front_half" and len(sh) + p.cap // 2 + 1 <= p.cap + 1:
            sh, q = sh + q[: p.cap // 2] + "Y", q[p.cap // 2 :]
        elif p.overflow == "back_half" and len(sh) + p.cap // 2 + 1 <= p.cap + 1:
            sh, q = sh + q[p.cap // 2 :] + "Y", q[: p.cap // 2]
        else:
            return
        s = s._replace(qs=put(s.qs, w, q), shared=sh)
        yield s
        if p.use_shared and len(s.shared) < p.cap:
            yield s._replace(shared=s.shared + "Y")


def put(t: tuple, i: int, v) -> tuple:
    return t[:i] + (v,) + t[i + 1 :]


def start(p: Policy, s: St, w: int, task: str, looked: bool = False) -> tuple[St | None, bool]:
    """(next state or None if T is polled, True)."""
    if task == "T":
        return None, True
    looks = 0 if looked or not p.interval else s.looks[w] + 1
    return s._replace(polling=put(s.polling, w, True), looks=put(s.looks, w, looks)), True


def choose(p: Policy, s: St, w: int):
    """What an idle worker w may do. Yields the next state, None if T is polled."""
    q = s.qs[w]
    if p.interval and s.looks[w] + 1 >= p.interval:
        if s.shared:
            yield start(p, s._replace(shared=s.shared[1:]), w, s.shared[0], looked=True)[0]
            return
        s = s._replace(looks=put(s.looks, w, 0 if p.early_look else -1))
    elif p.early_look and q and s.shared and s.looks[w] >= 1:
        yield start(p, s._replace(shared=s.shared[1:]), w, s.shared[0], looked=True)[0]
    if q:
        yield start(p, s._replace(qs=put(s.qs, w, q[1:])), w, q[0])[0]
        if p.busy_thief == "no":
            return
    elif s.shared:
        for k in range(2, min(len(s.shared), p.cap // 2 + 1) + 1) if p.shared_batch else ():
            t = s._replace(shared=s.shared[k:], qs=put(s.qs, w, s.shared[1:k]))
            yield start(p, t, w, s.shared[0], looked=True)[0]
        yield start(p, s._replace(shared=s.shared[1:]), w, s.shared[0], looked=True)[0]
        return
    for v in range(p.n_workers):
        if v == w:
            continue
        for got, rest in batches(p, s.qs[v]):
            if p.busy_thief == "merge":
                mine = "".join(sorted(q + got, key="OTY".index))
            else:
                mine = q + got
            if len(mine) > p.cap + 1:
                continue
            t = s._replace(qs=put(s.qs, v, rest))
            if p.first == "front":
                yield start(p, t._replace(qs=put(t.qs, w, mine[1:])), w, mine[0])[0]
            elif p.first == "back":
                yield start(p, t._replace(qs=put(t.qs, w, mine[:-1])), w, mine[-1])[0]
            else:
                yield t._replace(qs=put(t.qs, w, mine))
    if not q:
        yield s  # looked, stole nothing


def steps(p: Policy, s: St):
    """Yields (worker, next state or None)."""
    for w in range(p.n_workers):
        if s.polling[w]:
            for t in arrivals(p, s, w):
                t = t._replace(polling=put(t.polling, w, False))
                if p.lifo_cap and (p.lifo_cap == 99 or t.lifo[w] < p.lifo_cap):
                    # the poll woke a task into the LIFO slot; it runs next
                    n = min(t.lifo[w] + 1, MAX_LIFO_STATE)
                    yield w, t._replace(polling=put(t.polling, w, True), lifo=put(t.lifo, w, n))
                yield w, t._replace(lifo=put(t.lifo, w, 0))
        else:
            for t in choose(p, s, w):
                yield w, t


def initial(p: Policy):
    n = p.n_workers
    for k in range(p.cap):
        for places in product((False, True), repeat=n):
            base = St(("O" * k + "T",) + ("",) * (n - 1), places, (0,) * n, (0,) * n, "")
            yield base
            if p.use_shared:
                yield base._replace(qs=("O" * 2,) * n, shared="O" * k + "T")


def starves(p: Policy) -> tuple[int, St | None]:
    """(number of states, a state from which T can starve or None)."""
    ids: dict[St, int] = {}
    order: list[St] = []
    edges: list[list[tuple[int, int]]] = []
    for s in initial(p):
        if s not in ids:
            ids[s] = len(order)
            order.append(s)
    i = 0
    while i < len(order):
        out = []
        for w, t in steps(p, order[i]):
            if t is None:
                continue
            if t not in ids:
                ids[t] = len(order)
                order.append(t)
            out.append((w, ids[t]))
        edges.append(out)
        i += 1
        if i > 3_000_000:
            raise RuntimeError(f"{p.name}: too many states")
    comp = tarjan(edges)
    seen: dict[int, set[int]] = {}
    for a, out in enumerate(edges):
        for w, b in out:
            if comp[a] == comp[b]:
                seen.setdefault(comp[a], set()).add(w)
                if len(seen[comp[a]]) == p.n_workers:
                    return len(order), order[a]
    return len(order), None


def tarjan(edges: list[list[tuple[int, int]]]) -> list[int]:
    n = len(edges)
    index, low, comp = [-1] * n, [0] * n, [-1] * n
    stack: list[int] = []
    counter = n_comp = 0
    for root in range(n):
        if index[root] >= 0:
            continue
        work = [(root, 0)]
        index[root] = low[root] = counter
        counter += 1
        stack.append(root)
        while work:
            v, i = work[-1]
            if i < len(edges[v]):
                work[-1] = (v, i + 1)
                u = edges[v][i][1]
                if index[u] < 0:
                    index[u] = low[u] = counter
                    counter += 1
                    stack.append(u)
                    work.append((u, 0))
                elif comp[u] < 0:
                    low[v] = min(low[v], index[u])
                continue
            work.pop()
            if work:
                low[work[-1][0]] = min(low[work[-1][0]], low[v])
            if low[v] == index[v]:
                while True:
                    u = stack.pop()
                    comp[u] = n_comp
                    if u == v:
                        break
                n_comp += 1
    return comp


POLICIES = [
    Policy("B: front half, in order, first one runs at once"),
    Policy("B, 3 workers", n_workers=3, cap=3),
    Policy("B, any batch from the front", batch="any_front"),
    Policy("B, one task from the back", batch="one_back"),
    Policy("Tokio order: last stolen one runs first", first="back"),
    Policy("Tokio order, 3 workers", first="back", n_workers=3, cap=3),
    Policy("nothing runs at once", first="none"),
    Policy("thief not empty, appends", busy_thief="append"),
    Policy("thief not empty, merges by age", busy_thief="merge"),
    Policy("merge by age, 3 workers", busy_thief="merge", n_workers=3, cap=3),
    Policy("B + LIFO slot, no limit", lifo_cap=99),
    Policy("B + LIFO slot, at most 3 in a row", lifo_cap=3),
    Policy("shared queue, only when empty", use_shared=True, cap=3),
    Policy("shared queue, every 3rd poll", use_shared=True, interval=3, cap=3),
    Policy("planned Lion: shared batches", use_shared=True, interval=3, cap=3, shared_batch=True),
    Policy("overflow front half, shared batches", use_shared=True, interval=3, overflow="front_half", shared_batch=True),
    Policy("overflow back half, shared batches", use_shared=True, interval=3, overflow="back_half", shared_batch=True),
    Policy("overflow: new task to shared", use_shared=True, interval=3, overflow="new", cap=3),
    Policy("overflow: front half to shared", use_shared=True, interval=3, overflow="front_half"),
    Policy("overflow: back half to shared", use_shared=True, interval=3, overflow="back_half"),
]


def where(s: St) -> tuple[int, int]:
    """(worker holding T or -1 for the shared queue, tasks ahead of T)."""
    for w, q in enumerate(s.qs):
        if "T" in q:
            return w, q.index("T")
    return -1, s.shared.index("T")


def check_rank(p: Policy) -> str:
    """Tasks ahead of T never rise; they fall when T moves, or its worker starts a poll of its own queue."""
    todo, seen = list(initial(p)), set(initial(p))
    while todo:
        s = todo.pop()
        at, n = where(s)
        for w, t in steps(p, s):
            if t is None:
                continue
            at2, n2 = where(t)
            shared_look = p.interval and len(t.shared) < len(s.shared) and at >= 0
            took_poll = w == at and t.polling[w] and not s.polling[w] and not shared_look
            if n2 > n or ((at2 != at or took_poll) and n2 >= n):
                return f"RANK FAILS {s} -> {t}"
            if t not in seen:
                seen.add(t)
                todo.append(t)
    return f"rank holds in {len(seen)} states"


def main() -> None:
    only = sys.argv[1:]
    for p in POLICIES:
        if only and not any(o in p.name for o in only):
            continue
        try:
            n, s = starves(p)
        except RuntimeError as e:
            print(e, flush=True)
            continue
        verdict = f"CAN STARVE, e.g. from {s}" if s else "always polled"
        verdict += "; " + check_rank(p)
        print(f"{p.name:48} {n:8} states  {verdict}", flush=True)


if __name__ == "__main__":
    main()
