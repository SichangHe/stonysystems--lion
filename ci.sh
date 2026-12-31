#!/bin/bash
set -eo pipefail

cd "$(dirname "$0")"

if [ -f "$HOME/.cargo/env" ]; then
  . "$HOME/.cargo/env"
fi

echo "=========================================="
echo "lion CI: verify + build + test"
echo "=========================================="

# First, as it takes a second: what Verus cannot notice in the source.
if ! source_check="$(./tools/check_source.py)"; then
  echo "$source_check"
  exit 1
fi

# One folder for all crates, so that vstd is verified once, not once per crate.
export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$PWD/target}"

run_verify() {
  local name="$1"
  echo ""
  echo "######################################################################"
  echo "### [$name] verifying"
  echo "######################################################################"
  local log; log="$(mktemp)"
  # Cargo says nothing of a crate that it checked before; this makes it check again.
  touch "$name"/src/*.rs
  (cd "$name" && ./verify.sh) 2>&1 | tee "$log"
  # A run that verified nothing may still end well. The last line is of this crate, those before it of what it needs.
  if ! grep "verification results::" "$log" | tail -1 | grep -qE ":: [1-9][0-9]* verified, 0 errors"; then
    echo "### [$name] FAILED: Verus did not say that it verified anything here"
    exit 1
  fi
  rm "$log"
  echo "### [$name] PASSED"
}

# All verified crates, in dependency order: the shared framework and executor
# specs and the leaf data structures, the reactor and executor that build on
# them, the utility modules, and finally the lion-liveness composing layer.
run_verify lion-framework-spec
run_verify lion-executor-spec
run_verify lion-slab
run_verify lion-timer-wheel
run_verify lion-reactor-spec
run_verify lion-reactor
run_verify lion-executor
run_verify lion-utility
run_verify lion-liveness
run_verify lion-user-program

# The tests find what the proofs do not say. `lion` last: it is built on all others.
for name in lion-slab lion-timer-wheel lion-reactor lion-executor lion-utility lion; do
  echo ""
  echo "### [$name] testing"
  (cd "$name" && cargo test --release)
done

echo ""
echo "=========================================="
echo "All checks passed"
echo "=========================================="
