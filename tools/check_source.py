#!/usr/bin/env python3
"""What Verus cannot notice by itself in the source of the verified crates.

1. A `cfg` mark can make the compiler read other code than Verus. This lists every mark (tests aside), and fails on one
   that is neither a `use` line only for Verus, nor `#[cfg(test)]` before an item, nor in `ALLOWED_CFG`.
2. Two marks let a loop or a recursion go unproven to end: `exec_allows_no_decreases_clause` and `assume_termination`. This fails on
   one that is not in `ENDS_UNPROVEN`. Verus 0.2026.12.20.7c69201 has no others (`rust_verify/src/attributes.rs`).
3. It fails on what would lead it past the text it reads: `include!`, a `#[path]` out of the folder, and `cfg` under another name.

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
LINUX_LIKE = '#[cfg(any(target_os = "linux", target_os = "android"))]'
LINUX_LIKE_NOT_MIRI = '#[cfg(all(any(target_os = "linux", target_os = "android"), not(miri)))]'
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
    # Only Linux tells of TCP urgent data. Trusted, plain Rust. Elsewhere any short read may have more behind it.
    # Miri knows none.
    ("lion-reactor/src/io_driver.rs", LINUX_LIKE_NOT_MIRI, "let readable = readable.add(mio::Interest::PRIORITY);"),
    ("lion-reactor/src/io_driver.rs", LINUX_LIKE, "if e.is_priority() {"),
    ("lion-reactor/src/io_resource.rs", "cfg!", '!cfg!(any(target_os = "linux", target_os = "android")) || self.resource.has_urgent.load(std::sync::atomic::Ordering::SeqCst)'),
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
    ("lion-executor/src/types/task.rs", "pub fn wake_by_ref(&self, Tracked(one): Tracked<OneWake>) -> (r: Tracked<WakeNoted>)"),
]

SKIPPED = re.compile(
    r'//[^\n]*|\bb?r(#*)".*?"\1|b?"(?:\\.|[^"\\])*"|b?\'(?:\\.[^\']*|[^\'\\])\'', re.DOTALL)
MARK = re.compile(r"\bcfg\w*\s*[!(]|\bdebug_assert\w*\s*!")
RENAMED = re.compile(r"\b(?:cfg\w*|debug_assert(?:_\w+)?)\b(?!\s*[!(])")
UNPROVEN_END = re.compile(r"\b(?:exec_allows_no_decreases_clause|assume_termination)\b")
ELSEWHERE = re.compile(r"\binclude\s*!|\[\s*path\s*=")
ITEM = re.compile(r"(?:pub(?:\([\w ]+\))? )?(?:mod|fn|struct|impl)\b")
USE = re.compile(r"(?:pub(?:\([\w ]+\))? )?use\b[^;]*;[^\S\n]*(?=\n|$)")


def blank(source: str) -> str:
    """The source with comments and literals as spaces, so that offsets and lines stay."""
    def spaces(text: str) -> str:
        return re.sub(r"[^\n]", " ", text)

    parts, at = [], 0
    while found := re.compile(SKIPPED.pattern + r"|/\*", re.DOTALL).search(source, at):
        end = end_of_comment(source, found.start()) if found[0] == "/*" else found.end()
        parts += [source[at:found.start()], spaces(source[found.start():end])]
        at = end
    return "".join(parts) + source[at:]


def end_of_comment(source: str, start: int) -> int:
    """Where the comment that opens at `start` is closed. Comments may hold comments."""
    depth = 0
    for found in re.compile(r"/\*|\*/").finditer(source, start):
        depth += 1 if found[0] == "/*" else -1
        if depth == 0:
            return found.end()
    raise ValueError("a comment is not closed")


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
    """Each mark: its line number, its text, the line that it stands before or in, and whether that is a `use` alone."""
    code = without_test_modules(blank(source))
    for found in MARK.finditer(code):
        opening = re.compile(r"#!?\s*\[\s*$").search(code, 0, found.start())
        if opening and "cfg" in found[0]:
            end = end_of_group(code, code.index("[", opening.start()))
            mark = " ".join(source[opening.start():end].split())
            item = after_attributes(code, end)
            line = line_at(source, item) if mark[1] != "!" else ""
            is_use = USE.match(code, item) is not None and code[code.rfind("\n", 0, item) + 1:item].strip() == ""
        else:
            mark, line, is_use = re.sub(r"\s", "", found[0]), line_at(source, found.start()), False
        yield code.count("\n", 0, found.start()) + 1, mark, line, is_use


def is_allowed_everywhere(mark: str, line: str, is_use: bool) -> bool:
    return (
        mark == TRUSTED
        or (mark == "#[cfg(verus_keep_ghost)]" and is_use)
        or (mark == "#[cfg(test)]" and ITEM.match(line) is not None)
    )


def unproven_ends(source: str):
    code = blank(source)
    for found in UNPROVEN_END.finditer(code):
        opening = code.rfind("#", 0, found.start())
        is_of_all = code.startswith("#!", opening)
        yield code.count("\n", 0, found.start()) + 1, "all of the file" if is_of_all else line_at(source, after_attributes(code, opening))


def ways_past(source: str):
    """What would lead this script past the text that it reads."""
    code = without_test_modules(blank(source))
    for found in RENAMED.finditer(code):
        yield code.count("\n", 0, found.start()) + 1, f"`{found[0]}` without a call: {line_at(source, found.start())}"
    for found in ELSEWHERE.finditer(code):
        line = line_at(source, found.start())
        if not re.fullmatch(r'#\[path = "\w+\.rs"\]', line):
            yield code.count("\n", 0, found.start()) + 1, f"source from elsewhere: {line}"


def main() -> int:
    root = Path(__file__).resolve().parent.parent
    faults, unused_cfg, unused_ends = [], list(ALLOWED_CFG), list(ENDS_UNPROVEN)
    print("== cfg marks, tests aside ==")
    for path in sorted(p for crate in CRATES for p in (root / crate / "src").rglob("*.rs")):
        name, source = path.relative_to(root).as_posix(), path.read_text()
        faults += [f"{name}:{number}: {what}" for number, what in ways_past(source)]
        for number, mark, line, is_use in cfg_marks(source):
            print(f"  {name}:{number}: {mark} {line}")
            if (name, mark, line) in unused_cfg:
                unused_cfg.remove((name, mark, line))
            elif not is_allowed_everywhere(mark, line, is_use):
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
