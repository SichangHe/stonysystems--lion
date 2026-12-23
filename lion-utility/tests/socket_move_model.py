"""Every interleaving (sequentially consistent) of the move of a socket, see `move_here` in
lion-utility/src/net/io.rs, with two waiters, writes, a possible close, and the old reactor.

Waiters use one direction or two. Each may be on a worker (which moves) or elsewhere. After the move only the new
reactor reports events; the old one may still have one in hand. Usage: python3 socket_move_model.py (about a minute on 8 CPUs, 3 GB)
"""
from collections import deque
from multiprocessing import Pool


def run(movers, dirs, writes, old_polls, mut=None):
  """movers[i]: waiter i is on a worker. dirs[i]: its direction. Data arrives `writes[d]` times in direction d.
  old_polls: whether the old reactor is polled at all."""
  n, n_dirs = len(movers), max(dirs) + 1
  # Resources 0 (old) and 1 (new); per direction: ready, count, waker stored.
  # reg: which resources are registered; edge: per resource and direction, an event the OS has for it.
  # hand: per resource, what its reactor is about to do: None or (direction, step, waiters to wake).
  res0 = tuple((1, 0, 0) for _ in range(n_dirs))
  init = dict(data=(0,) * n_dirs, left=tuple(writes), res=(res0, res0), reg=(1, 0),
              edge=((0,) * n_dirs,) * 2, hand=(None, None), slot=0, lock=0, lists=(frozenset(),) * n_dirs,
              wakes=frozenset(), w=tuple(("run", 0, 0) for _ in range(n)), got=(0,) * n_dirs, dereg=0)
  keys = list(init)
  start = tuple(init.values())
  seen, queue, lost, ends = {start}, deque([start]), 0, 0
  put = lambda t, i, v: t[:i] + (v,) + t[i + 1:]

  def succ(state):
    s = dict(zip(keys, state))
    G = lambda **k: tuple({**s, **k}.values())
    data, res, edge, hand, w = s["data"], s["res"], s["edge"], s["hand"], s["w"]
    for d in range(n_dirs):
      if s["left"][d]:
        # An event for each reactor where it is registered.
        e = tuple(put(edge[r], d, 1) if s["reg"][r] else edge[r] for r in (0, 1))
        yield G(data=put(data, d, data[d] + 1), left=put(s["left"], d, s["left"][d] - 1), edge=e)
    for r in (0, 1):
      if r == 0 and not old_polls:
        continue
      setr = lambda d, v: put(res, r, put(res[r], d, v))
      if hand[r] is None:
        for d in range(n_dirs):
          if edge[r][d]:
            yield G(edge=put(edge, r, put(edge[r], d, 0)), hand=put(hand, r, (d, 0, frozenset())))
        continue
      d, step, who = hand[r]
      ready, count, waker = res[r][d]
      if step == 0:
        yield G(res=setr(d, (ready, count + 1, waker)), hand=put(hand, r, (d, 1, who)))
      elif step == 1:
        yield G(res=setr(d, (1, count, waker)), hand=put(hand, r, (d, 2, who)))
      elif step == 2:
        yield G(hand=put(hand, r, (d, 3, who) if waker else None))
      elif step == 3:
        yield G(hand=put(hand, r, None), wakes=s["wakes"] | s["lists"][d], lists=put(s["lists"], d, frozenset()))
    for i, (pc, r, count) in enumerate(w):
      d = dirs[i]
      W = lambda *t: put(w, i, t)
      ready, now, waker = res[r][d]
      setr = lambda v: put(res, r, put(res[r], d, v))
      if pc == "sleep":
        if i in s["wakes"]:
          yield G(wakes=s["wakes"] - {i}, w=W("run", 0, 0))
      elif pc == "run":
        r = s["slot"]
        yield G(w=W("op" if res[r][d][0] else "add", r, res[r][d][1]))
      elif pc == "op":
        if data[d]:
          yield G(data=put(data, d, 0), got=put(s["got"], d, 1), w=W("run", 0, 0))
        else:
          yield G(w=W("clear", r, count))
      elif pc == "clear":
        yield G(res=setr((ready if now != count else 0, now, waker)), w=W("add", r, count))
      elif pc == "add":
        yield G(lists=put(s["lists"], d, s["lists"][d] | {i}), w=W("store", r, count))
      elif pc == "store":
        yield G(res=setr((ready, now, 1)), w=W("look", r, count))
      elif pc == "look":
        # `set_waker` wakes the list if an event came.
        k = dict(wakes=s["wakes"] | s["lists"][d], lists=put(s["lists"], d, frozenset())) if ready else {}
        yield G(w=W("lock" if movers[i] and r == 0 else "slot", r, count), **k)
      elif pc == "slot":
        wake = s["slot"] != r and mut != "no look"
        yield G(w=W("sleep", 0, 0), wakes=s["wakes"] | ({i} if wake else frozenset()))
      elif pc == "lock" and not s["lock"]:
        if s["slot"]:
          yield G(w=W("slot", r, count))
        else:
          yield G(lock=1, w=W("register", r, count))
      elif pc == "register":
        # The OS reports what is there already.
        e = put(edge, 1, tuple(int(x > 0) for x in data)) if mut != "no first event" else edge
        yield G(reg=(s["reg"][0], 1), edge=e, w=W("wake 0" if mut == "slot last" else "set", r, count))
      elif pc == "set":
        yield G(slot=1, w=W("dereg", r, count))
      elif pc == "dereg":
        # An event that the old reactor has not taken yet is gone.
        yield G(reg=(0, s["reg"][1]), edge=put(edge, 0, (0,) * n_dirs), dereg=s["dereg"] + 1,
                w=W("unlock", r, count))
      elif pc == "unlock":
        yield G(lock=0, w=W("slot" if mut in ("no wake", "slot last") else "wake 0", r, count))
      elif pc.startswith("wake"):
        x = int(pc[5:])
        last = "set" if mut == "slot last" else "slot"
        yield G(wakes=s["wakes"] | s["lists"][x], lists=put(s["lists"], x, frozenset()),
                w=W(last if x + 1 == n_dirs else f"wake {x + 1}", r, count))

  while queue:
    state = queue.popleft()
    after = list(succ(state))
    s = dict(zip(keys, state))
    assert s["dereg"] <= 1, "deregistered twice"
    if not after:
      ends += 1
      # Waiters repeat for ever, so all data must have been taken.
      lost += any(s["data"])
    for t in after:
      if t not in seen:
        seen.add(t)
        queue.append(t)
  return len(seen), ends, lost


if __name__ == "__main__":
  cases = {
    "two workers, one direction": ((1, 1), (0, 0), (2,), 0),
    "the same, old reactor polled": ((1, 1), (0, 0), (2,), 1),
    "a worker and block_on, one direction": ((1, 0), (0, 0), (2,), 1),
    "a worker and block_on, two directions": ((1, 0), (0, 1), (1, 1), 1),
    "two workers, two directions": ((1, 1), (0, 1), (1, 1), 0),
  }
  mutants = (None, "no wake", "no look", "slot last", "no first event")
  jobs = [(mut, name) for mut in mutants for name in cases]
  with Pool(8) as pool:
    for (mut, name), result in zip(jobs, pool.starmap(run, [(*cases[name], mut) for mut, name in jobs], 1)):
      print("%-17s %-38s states %7d, ends %3d, with lost data %d" % (mut or "as written", name, *result))
