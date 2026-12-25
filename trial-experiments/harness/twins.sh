#!/bin/bash
# Lion as planned against itself, to learn how much noise there is and which runs to repeat. usage: twins.sh OUT_DIR ROUNDS
D=/dev/shm/lion_parity; X=/ssd1/sichangheagent/lion_parity_exp; O=$1; mkdir -p $O
taskset -c 8-23 python3 $X/standin_src/tokio-on-lion/postgres.py run $D/pg > $D/pg.log 2>&1 & pg=$!
trap 'kill -INT $pg; wait $pg' EXIT; sleep 2
for p in sws axum; do
  python3 $X/harness/run.py $p $O/most_$p.jsonl --rates 0 --secs 3 --warm 4 --arms tokio --rounds 3 || exit 1
  rates=$(python3 -c "import json,statistics as s;m=s.median(json.loads(l)['per_s'] for l in open('$O/most_$p.jsonl'));print(','.join(str(int(m*f)) for f in (.4,.8)))")
  python3 $X/harness/run.py $p $O/twins_$p.jsonl --rates $rates --secs 5 --warm 3 --arms lion,lion-twin --rounds $2 || exit 1
done
