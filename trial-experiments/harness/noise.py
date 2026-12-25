#!/usr/bin/env python3
"""How far do two runs of the same variant differ? noise.py FILE.jsonl: ratios twin / lion in each round, and what goes with a large one."""
import json, math, statistics as st, sys
rows = [json.loads(l) for l in open(sys.argv[1])]
bad = [r for r in rows if "failed" in r]; print(len(rows), "runs,", len(bad), "failed", [b["failed"] for b in bad][:2])
rows = [r for r in rows if "failed" not in r]
for rate in sorted({r["rate"] for r in rows}):
    by = {(r["round"], r["arm"]): r for r in rows if r["rate"] == rate}
    rounds = sorted({k[0] for k in by if (k[0], "lion") in by and (k[0], "lion-twin") in by})
    print(f"\nrate {rate:.0f}, {len(rounds)} rounds")
    for m in ("p50", "p90", "p99", "p999", "max", "cores"):
        x = [by[r, "lion-twin"][m] / by[r, "lion"][m] for r in rounds]
        allv = [by[r, a][m] for r in rounds for a in ("lion", "lion-twin")]
        print(f"  {m:5} median {st.median(allv):9.2f}  range {min(allv):9.2f} to {max(allv):9.2f}   twin/lion median {st.median(x):.3f}, single rounds {min(x):.2f} to {max(x):.2f}")
    for k in ("others_cores", "sibling_cores", "ready_not_running_cores", "late_over_100us", "late_p99", "late_p999", "mhz", "client_cores"):
        v = [by[r, a][k] for r in rounds for a in ("lion", "lion-twin")]; p = [math.log(by[r, a]["p99"]) for r in rounds for a in ("lion", "lion-twin")]
        c = st.correlation(v, p) if len(set(v)) > 1 else 0
        print(f"  {k:24} {min(v):.4g} / {st.median(v):.4g} / {max(v):.4g}   correlation with log p99 {c:+.2f}")
