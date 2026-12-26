#!/usr/bin/env python3
"""figures.py PROGRAM FILE.jsonl OUT_DIR: PROGRAM_load (load against P99) and PROGRAM_change (percent against Lion as planned)."""
import statistics as st, sys
from pathlib import Path
import matplotlib; matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.ticker import FuncFormatter, NullFormatter
sys.path.insert(0, str(Path(__file__).parent))
from analyse import ARMS, compare, load, value, noise
plt.rcParams.update({"font.size": 20, "pdf.fonttype": 42, "axes.spines.top": False, "axes.spines.right": False, "font.family": "DejaVu Sans"})
# One color and marker for each choice, on both runtimes, and safe for color-blind readers.
STYLE = {"": ("#2a78d6", "o"), "+both": ("#4a3aa7", "s"), "+waker": ("#eb6834", "^"), "+slot": ("#1baf7a", "D")}
LABEL = {"": "last worker's queue, no slot", "+slot": "+ slot", "+waker": "+ waker's queue", "+both": "+ both"}
def look(arm):
    if arm == "tokio": return "#111111", "X"
    return STYLE["+" + arm.split("+")[1] if "+" in arm else ""]

def save(fig, path):
    fig.savefig(path.with_suffix(".pdf"), bbox_inches="tight", pad_inches=0.05); fig.savefig(path.with_suffix(".png"), dpi=130, bbox_inches="tight", pad_inches=0.05); plt.close(fig)

def number(v, _=None): return f"{v:g}"

def by_load(cells, out, metric="p99", name="P99 latency (ms)"):
    rates = sorted({k[0] for k in cells if k[0]})
    fig, axes = plt.subplots(1, 2, figsize=(13, 5), sharey=True)
    mid = lambda arm: [st.median(value(d, metric) for k, d in cells.items() if k[0] == r and k[2] == arm) / 1000 for r in rates]
    for ax, title, arms in [(axes[0], "Lion", ["lion", "lion+slot", "lion+waker", "lion+both"]), (axes[1], "Tokio", ["tokio-changed", "tokio-changed+slot", "tokio-changed+waker", "tokio-changed+both"])]:
        for arm in arms + ["tokio"]:
            c, m = look(arm); released = arm == "tokio"
            ax.plot([r / 1000 for r in rates], mid(arm), color=c, marker=m, ms=10, lw=2.5, mec="white", mew=1, ls="--" if released else "-", label="released Tokio" if released else LABEL["+" + arm.split("+")[1] if "+" in arm else ""])
        ax.text(0.03, 0.95, title, transform=ax.transAxes, va="top", weight="bold")
        ax.set_yscale("log"); ax.set_xlim(0); ax.grid(axis="y", color="#dddddd"); ax.set_axisbelow(True); ax.set_xlabel("requests per second (thousands)")
        lo, hi = ax.get_ylim(); ticks = [a * 10 ** e for e in range(-3, 5) for a in (1, 1.5, 2, 3, 5, 7) if lo <= a * 10 ** e <= hi]
        ax.set_yticks(ticks); ax.yaxis.set_major_formatter(FuncFormatter(number)); ax.yaxis.set_minor_formatter(NullFormatter())
    axes[0].set_ylabel(name); h, l = axes[0].get_legend_handles_labels()
    fig.legend(h, l, loc="lower center", bbox_to_anchor=(0.5, 0.98), ncol=3, frameon=False)
    fig.tight_layout(); save(fig, out)

ROWS = {"lion+slot": "Lion + slot", "lion+waker": "Lion + waker's queue", "lion+both": "Lion + both", "tokio-changed": "changed Tokio, as Lion", "tokio-changed+slot": "changed Tokio + slot", "tokio-changed+waker": "changed Tokio + waker's q.", "tokio-changed+both": "changed Tokio + both", "tokio": "released Tokio"}
def by_change(cells, out):
    rates = sorted({k[0] for k in cells if k[0]}); top = max(rates) if rates else 0
    light = min(rates, key=lambda r: abs(r / top - 0.4 / 0.9)) if rates else None; heavy = min(rates, key=lambda r: abs(r / top - 0.8 / 0.9)) if rates else None
    panels = [(light, "p50", "P50,\nmedium load", "better"), (light, "p99", "P99,\nmedium load", "better"), (heavy, "p99", "P99,\nheavy load", "better"), (light, "cpu_us", "CPU time per\nrequest, medium", "better"), (0.0, "per_s", "requests per\nsecond, full speed", "more")]
    fig, axes = plt.subplots(1, len(panels), figsize=(19, 5.6), sharey=True)
    for ax, (rate, metric, title, _) in zip(axes, panels):
        band = noise(cells, rate, metric) or 0; ax.axvspan(-band, band, color="#e3e3e3", lw=0); ax.axvline(0, color="#555555", lw=1.5)
        ends = [band]; low = -band
        for i, arm in enumerate(ROWS):
            c = compare(cells, rate, arm, metric)
            if not c: continue
            color, marker = look(arm); y = -i - (0.5 if i > 2 else 0)
            ax.plot(c[1:3], [y, y], color=color, lw=3, solid_capstyle="butt"); ax.plot(c[0], y, marker=marker, color=color, ms=11, mec="white", mew=1)
            ax.text(1.03, y, (f"{c[0]:+.0f}%" if abs(c[0]) >= 0.5 else "0%"), transform=ax.get_yaxis_transform(), va="center", ha="left", fontsize=17); ends += [abs(c[1]), abs(c[2])]; low = min(low, c[1])
        ax.set_title(title, fontsize=19); half = max(max(ends) * 1.08, 4); ax.set_xlim(max(low * 1.08 - 0.12 * half, -half), half); ax.spines["left"].set_visible(False); ax.tick_params(axis="y", length=0)
        ax.xaxis.set_major_locator(matplotlib.ticker.MaxNLocator(2)); ax.xaxis.set_major_formatter(FuncFormatter(lambda v, _: f"{v:+.0f}%" if v else "0"))
        ax.set_xlabel("more is better →" if metric == "per_s" else "← less is better", fontsize=17)
    axes[0].set_yticks([-i - (0.5 if i > 2 else 0) for i in range(len(ROWS))], ROWS.values())
    fig.tight_layout(w_pad=2.2); save(fig, out)

if __name__ == "__main__":
    program, path, out = sys.argv[1], sys.argv[2], Path(sys.argv[3]); cells = load(path)[0]; out.mkdir(exist_ok=True)
    by_load(cells, out / f"{program}_load"); by_change(cells, out / f"{program}_change")
