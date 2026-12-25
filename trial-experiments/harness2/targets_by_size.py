"""Requests of static-web-server without its large files, to test whether long compressions cause Lion's long tail."""
from pathlib import Path
S = Path("/dev/shm/lion_parity/site"); W = Path("/dev/shm/lion_parity_more/cause"); L = Path("/dev/shm/lion_parity/sws.targets").read_text().split()
size = {p: (S / p[1:]).stat().st_size for p in set(L)}
for name, most in [("sws", 1 << 40), ("sws-small", 40_000)]:
    keep = [p for p in L if size[p] <= most]; (W / f"{name}.targets").write_text("\n".join(keep) + "\n"); print(name, len(keep), "requests, largest", max(size[p] for p in keep), "mean", sum(size[p] for p in keep) // len(keep))
