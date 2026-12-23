"""Can every worker sleep while the shared queue holds a task?

Two workers, one thread that pushes 2 tasks. Every read or write of shared state is one step, in one
agreed order (weaker memory orderings are not covered). Follows the planned rule: a pusher pushes,
then wakes an idle worker unless a worker is searching.
"""

from typing import NamedTuple


class St(NamedTuple):
    queue: int
    searching: frozenset[int]
    idle: frozenset[int]
    woken: frozenset[int]
    pc: tuple[str, ...]
    push_pc: str
    to_push: int


def push_steps(s: St):
    if s.push_pc == "push" and s.to_push:
        yield s._replace(queue=s.queue + 1, to_push=s.to_push - 1, push_pc="check")
    elif s.push_pc == "check":
        yield s._replace(push_pc="push" if s.searching else "wake")
    elif s.push_pc == "wake":
        if not s.idle:
            yield s._replace(push_pc="push")
        for w in s.idle:
            yield s._replace(idle=s.idle - {w}, woken=s.woken | {w}, push_pc="push")


def worker_steps(s: St, w: int, order: tuple[str, ...]):
    """After `search` found nothing, the worker does `order`, then sleeps."""

    def go(pc: str, **kw) -> St:
        return s._replace(pc=s.pc[:w] + (pc,) + s.pc[w + 1 :], **kw)

    pc = s.pc[w]
    after = {a: b for a, b in zip(order, (*order[1:], "sleep"))}
    found = {"searching": s.searching - {w}, "idle": s.idle - {w}}
    if pc == "top":
        yield go("top", queue=s.queue - 1) if s.queue else go("begin")
    elif pc == "begin":
        yield go("search", searching=s.searching | {w})
    elif pc == "search":
        yield go("top", queue=s.queue - 1, **found) if s.queue else go(order[0])
    elif pc == "list":
        yield go(after[pc], idle=s.idle | {w})
    elif pc == "stop":
        yield go(after[pc], searching=s.searching - {w})
    elif pc == "look":
        yield go("top", queue=s.queue - 1, **found) if s.queue else go(after[pc])
    elif pc == "sleep" and w in s.woken:
        yield go("top", woken=s.woken - {w})


def stuck(order: tuple[str, ...]) -> St | None:
    first = St(0, frozenset(), frozenset(), frozenset(), ("top", "top"), "push", 2)
    todo, seen = [first], {first}
    while todo:
        s = todo.pop()
        nexts = [*push_steps(s), *worker_steps(s, 0, order), *worker_steps(s, 1, order)]
        if not nexts and s.queue:
            return s
        for t in nexts:
            if t not in seen:
                seen.add(t)
                todo.append(t)
    return None


for order in (("list", "stop", "look"), ("stop", "list", "look"), ("list", "look", "stop"), ("look", "list", "stop")):
    print(" -> ".join(order), "|", stuck(order) or "never stuck")
