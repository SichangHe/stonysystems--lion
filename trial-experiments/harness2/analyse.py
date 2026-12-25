#!/usr/bin/env python3
"""Compares the variants within rounds. analyse.py FILE.jsonl [METRIC,..]   -> a table of percent against Lion as planned, with 95% intervals.
Only runs that were not disturbed count, or the last try of a cell. All rounds count that have both runs of a pair."""
import json, math, sys
from collections import defaultdict
from scipy.stats import t as student
ARMS = ["lion", "lion-twin", "lion+slot", "lion+waker", "lion+both", "tokio-changed", "tokio-changed+slot", "tokio-changed+waker", "tokio-changed+both", "tokio"]
NAMES = dict(zip(ARMS, ["Lion as planned", "Lion as planned, again", "Lion + slot", "Lion + waker's queue", "Lion + both", "Changed Tokio, like Lion", "Changed Tokio + slot", "Changed Tokio + waker's queue", "Changed Tokio + both", "Released Tokio"]))

def load(path):
    """{(rate, round, arm): the last try}, and what was left out."""
    cells, tries, failed, still = {}, defaultdict(int), [], defaultdict(int)
    for l in open(path):
        d = json.loads(l)
        if "failed" in d: failed.append((d["arm"], d["rate"], d["failed"][:120])); continue
        k = d["rate"], d["round"], d["arm"]
        if d["disturbed"]: tries[d["arm"]] += 1
        cells[k] = d
    for (_, _, arm), d in cells.items(): still[arm] += bool(d["disturbed"])
    return cells, dict(tries), dict(still), failed

def value(d, metric):
    if metric == "cpu_us": return d["cores"] * 1e6 / d["per_s"]   # CPU time per request
    return d[metric]

def compare(cells, rate, arm, metric, base="lion"):
    """Percent of ARM above BASE: mean of the log ratios of the rounds, with a 95% interval by Student's t; and the number of rounds."""
    x = [math.log(value(cells[k], metric) / value(cells[rate, k[1], base], metric)) for k in cells if k[0] == rate and k[2] == arm and (rate, k[1], base) in cells]
    n = len(x)
    if n < 3: return None
    m = sum(x) / n; sd = math.sqrt(sum((v - m) ** 2 for v in x) / (n - 1)); half = student.ppf(0.975, n - 1) * sd / math.sqrt(n)
    return tuple(100 * (math.exp(v) - 1) for v in (m, m - half, m + half)) + (n,)

def noise(cells, rate, metric):
    """The largest percent that the twins differ, with 95% certainty: half the width that an interval has if nothing differs, plus how far they really were apart."""
    c = compare(cells, rate, "lion-twin", metric)
    return max(abs(c[1]), abs(c[2])) if c else None

if __name__ == "__main__":
    cells, tries, still, failed = load(sys.argv[1])
    print("disturbed runs, repeated:", tries, "\ncells whose last try was still disturbed:", {k: v for k, v in still.items() if v}, "\nfailed:", failed[:5], len(failed))
    for metric in (sys.argv[2] if len(sys.argv) > 2 else "p50,p90,p99,p999,cpu_us,per_s").split(","):
        for rate in sorted({k[0] for k in cells}):
            if (metric == "per_s") != (rate == 0): continue
            base = sorted(value(d, metric) for k, d in cells.items() if k[0] == rate and k[2] == "lion")
            print(f"\n{metric} at {'full speed' if rate == 0 else f'{rate:.0f}/s'}: Lion as planned, median {base[len(base) // 2]:.1f}; twins agree within {noise(cells, rate, metric) or 0:.1f}%")
            for arm in ARMS[1:]:
                c = compare(cells, rate, arm, metric)
                if c: print(f"  {NAMES[arm]:32} {c[0]:+7.1f}%  [{c[1]:+7.1f}, {c[2]:+7.1f}]  {c[3]} rounds{'  *' if (c[1] > 0) == (c[2] > 0) and abs(c[0]) > (noise(cells, rate, metric) or 0) else ''}")
