#!/usr/bin/env python3
"""Checks that a program gets Lion wherever it asks for Tokio: `check.py DIR_OF_PROGRAM`. See `README.md`."""

import json
import subprocess
import sys
from pathlib import Path

from with_lion import own_manifest

HERE = Path(__file__).resolve().parent
REAL_SOURCE = "git+https://github.com/tokio-rs/tokio?"
# Whatever runs tasks, or is only there for that.
RUNTIME_FEATURES = {"rt", "rt-multi-thread", "test-util", "full"}



def problems(program: Path) -> list[str]:
    found = []
    for name in ("lion", "lion-utility"):
        mine = HERE / "lion" / name
        if (mine / "Cargo.toml").read_text() != own_manifest(name, (mine / "src").resolve().with_name("Cargo.toml").read_text()):
            found.append(f"the manifest here of {name} is old: run `with_lion.py`")
    command = ["cargo", "metadata", "--locked", "--format-version", "1"]
    metadata = json.loads(subprocess.run(command, cwd=program, check=True, stdout=subprocess.PIPE).stdout)
    packages = {package["id"]: package for package in metadata["packages"]}
    nodes = {node["id"]: node for node in metadata["resolve"]["nodes"]}
    tokios = [packages[id] for id in nodes if packages[id]["name"] == "tokio"]
    mine = [t["id"] for t in tokios if Path(t["manifest_path"]) == HERE / "Cargo.toml"]
    real = [t["id"] for t in tokios if (t["source"] or "").startswith(REAL_SOURCE)]
    if len(mine) != 1:
        found.append("the program does not use this crate")
    found += [f"another Tokio: {t['id']}" for t in tokios if t["id"] not in mine + real]
    for id in real:
        if features := RUNTIME_FEATURES.intersection(nodes[id]["features"]):
            found.append(f"the real Tokio has its runtime: {features}")
        for user in nodes:
            if any(dep["pkg"] == id for dep in nodes[user]["deps"]):
                if not Path(packages[user]["manifest_path"]).is_relative_to(HERE):
                    found.append(f"{user} uses the real Tokio")
    return found


if __name__ == "__main__":
    if found := problems(Path(sys.argv[1])):
        sys.exit("\n".join(found))
