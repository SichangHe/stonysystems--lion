#!/usr/bin/env python3
"""Puts another Lion under the stand-in: `with_lion.py LION_CHECKOUT NEW_DIR` makes a copy of the stand-in on that Lion.

If that Lion can count what its thieves do (feature `steal-stats`), the copy switches this on.
Without arguments, makes `lion/` here again, for the Lion that this folder is part of.
"""

import os
import re
import shutil
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
SOURCE = 'git = "https://github.com/tokio-rs/tokio", tag = "tokio-1.55.0"'


def own_manifest(name: str, manifest: str) -> str:
    """The manifest of Lion's crate, but with `tokio` from its repository. Of `lion`, without the features that make a runtime."""
    features = ', features = ["io-util"] }' if name == "lion" else r"\1"
    changed, n = re.subn(r'^tokio = \{ version = "1"(.*)$', f"tokio = {{ {SOURCE}{features}", manifest, flags=re.M)
    if n == 0:
        raise ValueError(f"no known line for `tokio` in the manifest of {name}")
    return changed


def link_lion(checkout: Path, lion: Path, *, relative: bool) -> None:
    def link(path: Path, target: Path) -> None:
        path.symlink_to(os.path.relpath(target, path.parent) if relative else target)

    lion.mkdir()
    for crate in sorted(manifest.parent for manifest in checkout.glob("lion*/Cargo.toml")):
        if crate.name not in ("lion", "lion-utility"):
            link(lion / crate.name, crate)
            continue
        (lion / crate.name).mkdir()
        (lion / crate.name / "Cargo.toml").write_text(own_manifest(crate.name, (crate / "Cargo.toml").read_text()))
        link(lion / crate.name / "src", crate / "src")
        if crate.name == "lion-utility":
            link(lion / crate.name / "lion-utility-spec", crate / "lion-utility-spec")


def main() -> None:
    if len(sys.argv) == 1:
        shutil.rmtree(HERE / "lion")
        return link_lion(HERE.parent, HERE / "lion", relative=True)
    checkout, new = Path(sys.argv[1]).resolve(), Path(sys.argv[2])
    new.mkdir()
    manifest = (HERE / "Cargo.toml").read_text()
    if "\nsteal-stats = " in (checkout / "lion-executor" / "Cargo.toml").read_text():
        plain = 'lion-executor = { path = "lion/lion-executor" }'
        assert plain in manifest
        manifest = manifest.replace(plain, plain.replace(" }", ', features = ["steal-stats"] }'))
    (new / "Cargo.toml").write_text(manifest)
    shutil.copy(HERE / "check.py", new)
    shutil.copy(HERE / "with_lion.py", new)
    shutil.copytree(HERE / "src", new / "src")
    link_lion(checkout, new / "lion", relative=False)


if __name__ == "__main__":
    main()
