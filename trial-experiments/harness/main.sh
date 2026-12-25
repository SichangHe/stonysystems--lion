#!/bin/bash
# The comparison of all variants on one real program. usage: main.sh PROGRAM OUT_DIR ROUNDS
D=/dev/shm/lion_parity; X=/ssd1/sichangheagent/lion_parity_exp; p=$1; O=$2; mkdir -p $O
if [ $p = axum ]; then
  taskset -c 8-23 python3 $X/standin_src/tokio-on-lion/postgres.py run $D/pg > $D/pg.log 2>&1 & pg=$!
  trap 'kill -INT $pg; wait $pg' EXIT; sleep 2
fi
[ -f $O/most_$p.jsonl ] || python3 $X/harness/run.py $p $O/most_$p.jsonl --rates 0 --secs 4 --warm 4 --arms tokio --rounds 5 || exit 1
rates=$(python3 -c "import json,statistics as s;m=s.median(json.loads(l)['per_s'] for l in open('$O/most_$p.jsonl'));print(','.join(str(int(m*f)) for f in (.2,.4,.6,.8,.9))+',0')")
python3 $X/harness/run.py $p $O/$p.jsonl --rates $rates --secs 10 --warm 4 --rounds $3
