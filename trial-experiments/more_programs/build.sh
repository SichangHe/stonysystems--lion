#!/bin/bash
# Builds each program on Lion (all variants in one binary), on changed Tokio (same), and on released Tokio, one after the other.
# Sources: programs/PROGRAM_KIND. Build files are in memory; the binaries go to bin/.
# usage, at the low priority of cpu-run and on CPUs 104-127: build.sh PROGRAM_KIND...
M=$(dirname "$(readlink -f "$0")"); D=/dev/shm/lion_parity_more; mkdir -p "$D" "$M/bin"
for n in "$@"; do
  case ${n%_*} in skytable) b=skyd ;; skybench) b=sky-bench ;; skysh) b=skysh ;; pingora) b=proxy ;; *) echo "unknown $n"; exit 2 ;; esac
  export CARGO_TARGET_DIR=$D/$n CARGO_BUILD_BUILD_DIR=$D/$n CARGO_INCREMENTAL=0
  cd "$M/programs/$n" || exit 1
  cargo update -q -p tokio --precise 1.55.0 >"$D/$n.out" 2>&1
  if ! cargo build --release -p "$b" -j 8 >>"$D/$n.out" 2>&1; then echo "$n FAILED"; grep -A12 "^error" "$D/$n.out" | head -60
  elif grep -q "patch.unused" Cargo.lock; then echo "$n FAILED: its patch of Tokio was not used"
  else cp "$D/$n/release/$b" "$M/bin/$n" && echo "$n built"; fi
done
