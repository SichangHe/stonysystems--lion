#!/bin/bash
# Builds made_up on each runtime, with build files in memory. usage: build.sh [KIND..]
X=/ssd1/sichangheagent/lion_parity_exp; D=/dev/shm/lion_parity_more
for k in ${@:-lion changed tokio}; do (
  n=made_up_$k; cd $X/programs/$n; cp $X/made_up/src/main.rs src/
  export CARGO_TARGET_DIR=$D/$n CARGO_BUILD_BUILD_DIR=$D/$n CARGO_INCREMENTAL=0
  cargo update -q -p tokio --precise 1.55.0 > $D/$n.out 2>&1
  cargo build --release -j 4 >> $D/$n.out 2>&1 && ! grep -q patch.unused Cargo.lock && cp $D/$n/release/made_up $X/more_programs/bin/$n && echo "$n built" || { echo "$n FAILED"; grep -A9 '^error' $D/$n.out | head -30; }
) & done; wait
