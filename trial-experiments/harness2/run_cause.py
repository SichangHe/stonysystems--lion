#!/usr/bin/env python3
"""Measures the variants of one program side by side, with the resources of each run.

run.py PROGRAM OUT.jsonl --rounds N --rates R,R --warm S --secs S [--arms a,b]     (rate 0: the most it can handle)
Each round has each arm at each rate once, in random order, each time a new process. The requests are the same for all arms of a round.
Latencies are only written to the file. What is printed says only whether the runs were disturbed.
"""
import argparse, json, os, random, shutil, socket, subprocess, sys, time
from pathlib import Path

X = Path("/ssd1/sichangheagent/lion_parity_exp"); D = Path("/dev/shm/lion_parity")
M = X / "more_programs"; W = Path("/dev/shm/lion_parity_more/cause")   # for Skytable and Pingora
FIRST = int(os.environ.get("FIRST_CPU", "32")) # other CPUs only to try the script out
SERVER = list(range(FIRST, FIRST + 8)); SIBLINGS = [(c + 64) % 128 for c in SERVER]   # one L3 cache; second hardware threads
CLIENT = os.environ.get("CLIENT_CPUS", "24-31"); DATABASE = "8-23"  # used by twins.sh
GUARD = os.environ.get("GUARD", "0") == "1"
TICK = os.sysconf("SC_CLK_TCK")
CHANGED = "wake=direct,locked=1,calm=1,global=0"
def lion(waker, slot): return ("lion", {"LION_TRIAL_WAKERS_QUEUE": str(waker), "LION_TRIAL_SLOT": str(slot)})
def changed(waker, slot): return ("changed", {"TOKIO_QUEUES": f"{CHANGED},workers={1 - waker},lifo={slot}"})
ARMS = {
    "lion": lion(0, 0), "lion-twin": lion(0, 0), "lion+slot": lion(0, 1), "lion+waker": lion(1, 0), "lion+both": lion(1, 1),
    "tokio-changed": changed(0, 0), "tokio-changed+slot": changed(0, 1), "tokio-changed+waker": changed(1, 0), "tokio-changed+both": changed(1, 1),
    "tokio": ("tokio", {}),
    "tokio-changed+nopause": ("nopause", changed(0, 0)[1]), "tokio-changed+handoff": ("changed", {"TOKIO_QUEUES": changed(0, 0)[1]["TOKIO_QUEUES"] + ",handoff=1"}),
}

client = [c for part in CLIENT.split(",") for c in range(int(part.split("-")[0]), int(part.split("-")[-1]) + 1)]

PASSWORD = "benchmark-only-password"; KEYS = 100_000
PORT = {"skytable": 12003, "pingora": 12080}

def program(name, kind):
    if name.startswith("skytable"): # its files are in memory, new for each run
        return [str(M / "bin" / f"skytable_{kind}"), "--mode", "dev", "--auth-plugin", "pwd", "--auth-root-password", PASSWORD, "--endpoint", "tcp@127.0.0.1:12003"], {}, None
    if name == "pingora":
        return [str(M / "bin" / f"pingora_{kind}"), "-c", str(W / "pingora.yaml")], {"LISTEN": "127.0.0.1:12080", "UPSTREAM": "127.0.0.1:12081", "RUST_LOG": "error"}, "/std/index.html"
    exe = str(X / "bin" / f"{name.split(chr(45))[0]}_{kind}")
    if name.startswith("sws"):
        return [exe, "--host", "127.0.0.1", "--port", "8100", "--root", str(D / "site"), "--log-level", "error"], {}, "/std/index.html"
    env = dict(l.split("=", 1) for l in (D / "pg/env").read_text().splitlines() if "=" in l)
    return [exe], env, "/db"

def stat():
    """Per CPU: seconds in programs, in interrupts, idle."""
    out = {}
    for l in open("/proc/stat"):
        if l.startswith("cpu") and l[3].isdigit():
            f = l.split(); v = [int(x) / TICK for x in f[1:9]]
            out[int(f[0][3:])] = (v[0] + v[1] + v[2], v[5] + v[6], v[3] + v[4])
    return out

def threads(pid):
    """CPU seconds, and seconds ready but not running, summed over the live threads; context switches."""
    run = wait = switches = 0
    for t in os.listdir(f"/proc/{pid}/task"):
        try:
            a, b, _ = open(f"/proc/{pid}/task/{t}/schedstat").read().split()
            run += int(a) / 1e9; wait += int(b) / 1e9
            switches += sum(int(l.split()[1]) for l in open(f"/proc/{pid}/task/{t}/status") if "ctxt_switches" in l)
        except (FileNotFoundError, ProcessLookupError): pass
    # Threads that ended are only counted in the time of the process, which comes in steps of 10 ms.
    f = open(f"/proc/{pid}/stat").read().rsplit(")", 1)[1].split()
    return (int(f[11]) + int(f[12])) / TICK, wait, switches

def mhz(): return sum(int(open(f"/sys/devices/system/cpu/cpu{c}/cpufreq/scaling_cur_freq").read()) for c in SERVER) / len(SERVER) / 1000

def answers(path, port):
    import http.client
    try:
        if path is None: socket.create_connection(("127.0.0.1", port), 2).close(); return True
        c = http.client.HTTPConnection("127.0.0.1", port, timeout=2); c.request("GET", path)
        r = c.getresponse(); r.read(); return r.status == 200
    except OSError: return False

def one(name, arm, rate, warm, secs, conns, seed, targets):
    kind, settings = ARMS[arm]
    cmd, env, probe = program(name, kind)
    port = PORT.get(name.split("-")[0], 8100); home = W / "home"
    if answers(probe, port): sys.exit(f"something already answers on port {port}")
    if home.exists(): shutil.rmtree(home)
    home.mkdir()
    log = open(W / "server.log", "w+")
    # The same length for all settings: the size of the environment can move the stack.
    pad = "x" * (400 - sum(len(k) + len(v) for k, v in settings.items()))
    p = subprocess.Popen(["taskset", "-c", f"{SERVER[0]}-{SERVER[-1]}", *cmd], env={**env, **settings, "TOKIO_WORKER_THREADS": "8", "PAD": pad}, stdout=log, stderr=log, cwd=home)
    guard = subprocess.Popen([str(D / "guard"), *map(str, SIBLINGS)]) if GUARD else None
    try:
        end = time.time() + 20
        while not answers(probe, port):
            if p.poll() is not None or time.time() > end: log.seek(0); sys.exit(f"{arm} did not start: {log.read()[-600:]}")
            time.sleep(0.02)
        with_password = {**os.environ, "PASSWORD": PASSWORD} if name.startswith("skytable") else dict(os.environ)
        if name.startswith("skytable"):
            subprocess.run(["taskset", "-c", CLIENT, str(W / "load2"), str(port), "0", "1", "0", "0", "0", str(targets), f"fill {KEYS}"], env=with_password, check=True, timeout=60)
        load = subprocess.Popen([str(W / "load2"), str(port), str(rate), str(conns), str(warm), str(secs), str(seed), str(targets), ",".join(map(str, client))], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, env=with_password)
        first = load.stderr.readline() # after all connections are open
        if first != "start\n": return {"arm": arm, "rate": rate, "seed": seed, "failed": first + load.stderr.read()[-300:]}
        time.sleep(0.2 + warm)
        s0, t0, w0 = stat(), threads(p.pid), time.time(); clock = []
        while time.time() < w0 + secs - 0.3: clock.append(mhz()); time.sleep(0.25)
        s1, t1, w = stat(), threads(p.pid), time.time() - w0
        rss = int(next(l for l in open(f"/proc/{p.pid}/status") if l.startswith("VmHWM")).split()[1]) / 1024
        text, err = load.communicate(timeout=60)
        if load.returncode: return {"arm": arm, "rate": rate, "seed": seed, "failed": err[-300:]}
    finally:
        p.kill(); p.wait()
        if guard: guard.kill(); guard.wait()
        shutil.rmtree(home)
    log.seek(0); said = log.read()
    if kind == "lion" and "tokio-on-lion" not in said: sys.exit("this is not Lion")
    d = lambda cpus, i: sum(s1[c][i] - s0[c][i] for c in cpus) / w
    cores = (t1[0] - t0[0]) / w
    return {"program": name, "arm": arm, "rate": rate, "seed": seed, "at": round(w0, 1), **json.loads(text),
            "cores": round(cores, 3), # The time of a thread in `schedstat` includes interrupts that came while it ran.
            "others_cores": round(d(SERVER, 0) + d(SERVER, 1) - cores, 3), "interrupt_cores": round(d(SERVER, 1), 3),
            "sibling_cores": round(d(SIBLINGS, 0) + d(SIBLINGS, 1), 3), "ready_not_running_cores": round((t1[1] - t0[1]) / w, 4),
            "switches_per_s": round((t1[2] - t0[2]) / w), "mhz": round(sum(clock) / len(clock)), "peak_mb": round(rss),
            "client_cores": round(d(client, 0) + d(client, 1), 2), "machine_cores": round(d(s1, 0), 1), "says": [l for l in said.splitlines() if "tokio-on-lion" in l][:1], "errors_logged": sum("ERROR" in l or "panic" in l for l in said.splitlines())}

# Fixed on Dec 25, 2026 from runs of Lion as planned alone (raw/twins_1225, raw/client2_1225), before any comparison of variants. Only what comes from
# outside of the program under test: a limit on what depends on the variant would favor some of them.
LIMITS = {"late_over_100us": 0.0005, "sibling_cores": 0.8, "others_cores": 0.5}
MAX_TRIES = int(os.environ.get("MAX_TRIES", "4")) # 1 only to try the script out

def disturbed(d): return [k for k, limit in LIMITS.items() if d.get(k, 0) > limit]

def main():
    a = argparse.ArgumentParser(); a.add_argument("program"); a.add_argument("out")
    a.add_argument("--rounds", type=int, default=1); a.add_argument("--first", type=int, default=1); a.add_argument("--rates", default="0"); a.add_argument("--warm", type=float, default=2)
    a.add_argument("--secs", type=float, default=5); a.add_argument("--conns", type=int, default=128); a.add_argument("--arms", default=",".join(ARMS))
    a = a.parse_args()
    for r in range(a.first, a.first + a.rounds):
        cells = [(arm, float(rate)) for arm in a.arms.split(",") for rate in a.rates.split(",")]
        random.Random(r * 7919).shuffle(cells)
        tries = {}
        while cells:
            arm, rate = cells.pop(0)
            tries[arm, rate] = t = tries.get((arm, rate), 0) + 1
            d = one(a.program, arm, rate, a.warm, a.secs, a.conns, r, W / f"{a.program}.targets")
            d.update(round=r, attempt=t, disturbed=disturbed(d), client_cpus=CLIENT)
            # All runs are kept in the file, also the disturbed ones. Those run again at the end of their round.
            if d["disturbed"] and t < MAX_TRIES: cells.append((arm, rate))
            with open(a.out, "a") as f: f.write(json.dumps(d) + "\n")
            print(r, arm, rate, d.get("failed") or f"disturbed={d['disturbed']} late={d['late_over_100us']} siblings={d['sibling_cores']} others={d['others_cores']}", flush=True)

main()
