#!/bin/bash
# Existing tests of a Lion crate, under each of the four variants at once. usage: tests4.sh CRATE
export CARGO_TARGET_DIR=/dev/shm/lion_parity/t CARGO_BUILD_BUILD_DIR=/dev/shm/lion_parity/b CARGO_INCREMENTAL=0
cd /ssd1/sichangheagent/lion_parity/$1 || exit 1
cargo test --release --no-run -j 12 > /dev/shm/lion_parity/$1.build 2>&1 || { grep -A6 '^error' /dev/shm/lion_parity/$1.build; exit 1; }
for v in 00 01 10 11; do
  LION_TRIAL_WAKERS_QUEUE=${v:0:1} LION_TRIAL_SLOT=${v:1:1} timeout 200 cargo test --release --no-fail-fast > /dev/shm/lion_parity/$1.$v 2>&1 &
done; wait
for v in 00 01 10 11; do
  echo "== $1 waker's queue=${v:0:1} slot=${v:1:1}: $(grep -c '^test .* ok$' /dev/shm/lion_parity/$1.$v) ok, $(grep -c '^test .*FAILED' /dev/shm/lion_parity/$1.$v) failed"
  grep -E '^test .*FAILED|panicked at|running for over|SIG|could not compile' /dev/shm/lion_parity/$1.$v | sort | uniq -c | head -20
done
