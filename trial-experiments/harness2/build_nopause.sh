#!/bin/bash
# Builds static-web-server on changed Tokio without its pause, as build_all.sh does the others.
X=/ssd1/sichangheagent/lion_parity_exp; n=sws_nopause; D=/dev/shm/lion_parity_more/$n; cd $X/programs/$n
export CARGO_TARGET_DIR=$D CARGO_BUILD_BUILD_DIR=$D CARGO_INCREMENTAL=0
cargo build --release --bin static-web-server -j 16 > $D.out 2>&1 && cp $D/release/static-web-server $X/bin/$n && echo built || tail -20 $D.out
