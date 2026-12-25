#!/bin/bash
# The comparison of all variants on Skytable or Pingora. usage: main2.sh skytable-a|skytable-b|pingora OUT_DIR ROUNDS
W=/dev/shm/lion_parity_more/h2; X=/ssd1/sichangheagent/lion_parity_exp; p=$1; O=$2; mkdir -p $O
if [ $p = pingora ]; then
  # The server behind the proxy: static-web-server on released Tokio, which does not compress.
  taskset -c 8-23 $X/bin/sws_tokio -a 127.0.0.1 -p 12081 -d /dev/shm/lion_parity/site -g error --compression false > $W/up.log 2>&1 & up=$!
  trap 'kill $up; wait $up' EXIT; sleep 1
fi
[ -f $O/most_$p.jsonl ] || python3 $X/harness2/run2.py $p $O/most_$p.jsonl --rates 0 --secs 4 --warm 4 --arms tokio --rounds 5 || exit 1
case $p in skytable*) shares=.4,.6,.8;; *) shares=.2,.4,.6,.8,.9;; esac # a run of Skytable takes 12 s longer, for its logins and data
rates=$(python3 -c "import json,statistics as s;m=s.median(json.loads(l)['per_s'] for l in open('$O/most_$p.jsonl'));print(','.join(str(int(m*f)) for f in ($shares))+',0')")
python3 $X/harness2/run2.py $p $O/$p.jsonl --rates $rates --secs 10 --warm 4 --rounds $3
