#!/bin/bash
# What is left of the comparison after the stop at 14:01 on Dec 25: static-web-server from round 8 on, then the other programs, 12 rounds each.
# Round 8 of static-web-server was cut off by the stop, so it is run again whole; its 44 runs are kept in sws_cut_round8.jsonl.
X=/ssd1/sichangheagent/lion_parity_exp; O=$X/raw/main_1225; R=$X/raw/more_1225; mkdir -p $R
sha256sum $X/more_programs/bin/* > $R/binaries.sha256
rates=$(python3 -c "import json,statistics as s;m=s.median(json.loads(l)['per_s'] for l in open('$O/most_sws.jsonl'));print(','.join(str(int(m*f)) for f in (.2,.4,.6,.8,.9))+',0')")
say() { echo "$(date '+%F %T') $*" >> $O/steps; }
say start
python3 $X/harness/run.py sws $O/sws.jsonl --rates $rates --secs 10 --warm 4 --first 8 --rounds 5 >> $O/log 2>&1; say "sws ended, status $?"
$X/harness/main.sh axum $O 12 >> $O/log 2>&1; say "axum ended, status $?"
for p in pingora skytable-b skytable-a; do $X/harness2/main2.sh $p $R 12 >> $R/log 2>&1; say "$p ended, status $?"; done
say done
