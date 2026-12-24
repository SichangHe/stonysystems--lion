#!/usr/bin/env python3
"""What Verus cannot notice by itself in the source of the verified crates.

1. A `cfg` mark can make the compiler read other code than Verus. This lists every mark (tests aside), and fails on one
   that is neither a `use` line only for Verus, nor `#[cfg(test)]` before an item, nor in `ALLOWED_CFG`.
2. `exec_allows_no_decreases_clause` lets a loop or a recursion go unproven to end. This fails on one that is not in `ENDS_UNPROVEN`.

It reads text and expands no macros, so a mark that a macro of another crate brings goes unseen.
"""

import re
import sys
from pathlib import Path

CRATES = [
    "lion-framework-spec", "lion-executor-spec", "lion-reactor-spec", "lion-slab", "lion-timer-wheel",
    "lion-reactor", "lion-executor", "lion-utility", "lion-liveness",
]

TRUSTED = "#![cfg_attr(verus_keep_ghost, verus::trusted)]"
LINUX = '#[cfg(all(target_os = "linux", not(miri)))]'
NOT_LINUX = '#[cfg(not(all(target_os = "linux", not(miri))))]'
POOL = "lion-executor/src/blocking.rs"

# (file, mark, the line that it stands before or in). Each says why it is harmless.
ALLOWED_CFG = [
    # Ghost types: plain builds have their names only.
    ("lion-executor/src/types/task_state.rs", "#[cfg(not(verus_keep_ghost))]", "pub struct Shared<T>(std::marker::PhantomData<T>);"),
    ("lion-utility/src/sync/permit_kernel.rs", "#[cfg(not(verus_keep_ghost))]", "pub mod PermitSm {"),
    ("lion-utility/src/sync/permit_kernel.rs", "#[cfg(verus_keep_ghost)]", "tokenized_state_machine! {"),
    # A file of proofs.
    ("lion-utility/src/sync/semaphore.rs", "#[cfg(verus_keep_ghost)]", "mod served;"),
    # Says only that this function is trusted.
    ("lion-utility/src/sync/mod.rs", "#[cfg_attr(verus_keep_ghost, verus::trusted)]", "fn block_on<F: std::future::Future>(future: F) -> F::Output {"),
    # Only looks, in debug builds.
    ("lion-utility/src/sync/queue.rs", "debug_assert!", "debug_assert!(matches!(action, WaitAction::Park(_)));"),
    # The pool of threads is trusted, plain Rust. It measures its load on Linux only, and its tests let a start fail.
    (POOL, "#[cfg(test)]", "failing: std::sync::atomic::AtomicI64,"),
    (POOL, "#[cfg(test)]", "failing: Default::default(),"),
    (POOL, "#[cfg(test)]", "{"),
    (POOL, "cfg!", 'let thread = if cfg!(all(target_os = "linux", not(miri))) {'),
    (POOL, LINUX, "fn time_queued() -> Option<f64> {"),
    (POOL, LINUX, "fn cpu_time(of: OfWhom) -> f64 {"),
    (POOL, LINUX, "fn n_waits() -> i64 {"),
    (POOL, NOT_LINUX, "fn time_queued() -> Option<f64> {"),
    (POOL, NOT_LINUX, "fn cpu_time(_: OfWhom) -> f64 {"),
    (POOL, NOT_LINUX, "fn n_waits() -> i64 {"),
]

# (file, the function). `TCB_and_limitations.md` argues why each ends.
ENDS_UNPROVEN = [
    ("lion-reactor/src/readiness.rs", "pub fn clear(&self, seen: u32, bit: u32)"),
]

SKIPPED = re.compile(
    r'//[^\n]*|/\*.*?\*/|\bb?r(#*)".*?"\1|b?"(?:\\.|[^"\\])*"|b?\'(?:\\.[^\']*|[^\'\\])\'', re.DOTALL)
MARK = re.compile(r"\bcfg\w*\s*[!(]|\bdebug_assert\w*\s*!")
ITEM = re.compile(r"(?:pub(?:\([\w ]+\))? )?(?:mod|fn|struct|impl)\b")
USE = re.compile(r"(?:pub(?:\([\w ]+\))? )?use\b")


def blank(source: str) -> str:
    """The source with comments and literals as spaces, so that offsets and lines stay."""
    return SKIPPED.sub(lambda m: re.sub(r"[^\n]", " ", m[0]), source)


def end_of_group(code: str, start: int) -> int:
    """Where the bracket that opens at `start` is closed."""
    depth = 0
    for at in range(start, len(code)):
        if code[at] in "([{":
            depth += 1
        elif code[at] in ")]}":
            depth -= 1
            if depth == 0:
                return at + 1
    raise ValueError("a bracket is not closed")


def after_attributes(code: str, at: int) -> int:
    """Where the code that the attributes at `at` stand before begins."""
    while attribute := re.compile(r"\s*#!?\s*\[").match(code, at):
        at = end_of_group(code, attribute.end() - 1)
    return re.compile(r"\s*").match(code, at).end()


def without_test_modules(code: str) -> str:
    for test in re.finditer(r"#\[cfg\(test\)\]\s*mod \w+ (?=\{)", code):
        end = end_of_group(code, test.end())
        code = code[:test.start()] + re.sub(r"[^\n]", " ", code[test.start():end]) + code[end:]
    return code


def line_at(source: str, at: int) -> str:
    return source[source.rfind("\n", 0, at) + 1:].split("\n", 1)[0].strip()


def cfg_marks(source: str):
    """Each mark: its line number, its text, and the line that it stands before or in."""
    code = without_test_modules(blank(source))
    for found in MARK.finditer(code):
        opening = re.compile(r"#!?\s*\[\s*$").search(code, 0, found.start())
        if opening and "cfg" in found[0]:
            end = end_of_group(code, code.index("[", opening.start()))
            mark = " ".join(source[opening.start():end].split())
            line = line_at(source, after_attributes(code, end)) if mark[1] != "!" else ""
        else:
            mark, line = re.sub(r"\s", "", found[0]), line_at(source, found.start())
        yield code.count("\n", 0, found.start()) + 1, mark, line


def is_allowed_everywhere(mark: str, line: str) -> bool:
    return (
        mark == TRUSTED
        or (mark == "#[cfg(verus_keep_ghost)]" and USE.match(line) is not None)
        or (mark == "#[cfg(test)]" and ITEM.match(line) is not None)
    )


def unproven_ends(source: str):
    code = blank(source)
    for found in re.finditer(r"\bexec_allows_no_decreases_clause\b", code):
        opening = code.rfind("#", 0, found.start())
        is_of_all = code.startswith("#!", opening)
        yield code.count("\n", 0, found.start()) + 1, "all of the file" if is_of_all else line_at(source, after_attributes(code, opening))


def main() -> int:
    root = Path(__file__).resolve().parent.parent
    faults, unused_cfg, unused_ends = [], list(ALLOWED_CFG), list(ENDS_UNPROVEN)
    print("== cfg marks, tests aside ==")
    for path in sorted(p for crate in CRATES for p in (root / crate / "src").rglob("*.rs")):
        name, source = path.relative_to(root).as_posix(), path.read_text()
        for number, mark, line in cfg_marks(source):
            print(f"  {name}:{number}: {mark} {line}")
            if (name, mark, line) in unused_cfg:
                unused_cfg.remove((name, mark, line))
            elif not is_allowed_everywhere(mark, line):
                faults.append(f"{name}:{number}: a cfg mark that is not on the list: {mark} {line}")
        for number, item in unproven_ends(source):
            if (name, item) in unused_ends:
                unused_ends.remove((name, item))
                print(f"  {name}:{number}: not proven to end, but on the list: {item}")
            else:
                faults.append(f"{name}:{number}: not proven to end, and not on the list: {item}")
    faults += [f"on a list in {Path(__file__).name}, but no longer there: {' '.join(entry)}" for entry in unused_cfg + unused_ends]
    for fault in faults:
        print(f"FLAG: {fault}")
    return 1 if faults else 0


if __name__ == "__main__":
    sys.exit(main())
