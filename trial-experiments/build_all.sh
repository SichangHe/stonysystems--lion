#!/bin/bash
# Builds each program on Lion (all four variants in one binary), on changed Tokio (same), and on released Tokio.
# Build files are in memory; the binaries go to bin/. usage: build_all.sh PROGRAM...
X=/ssd1/sichangheagent/lion_parity_exp; D=/dev/shm/lion_parity/prog; mkdir -p $D
one() {
  local p=$1 k=$2 n=$1_$2; cd $X/programs/$n || return 1
  export CARGO_TARGET_DIR=$D/$n CARGO_BUILD_BUILD_DIR=$D/$n CARGO_INCREMENTAL=0
  cargo update -q -p tokio --precise 1.55.0 > $D/$n.out 2>&1
  case $p in axum) b=axum-pg-pool; export RUSTFLAGS="-C target-cpu=native";; sws) b=static-web-server;; esac
  cargo build --release --bin $b -j 6 >> $D/$n.out 2>&1 && cp $D/$n/release/$b $X/bin/$n && echo "$n built" || { echo "$n FAILED"; grep -A8 '^error' $D/$n.out | head -40; }
}
for p in "$@"; do for k in lion changed tokio; do one $p $k & done; done; wait
