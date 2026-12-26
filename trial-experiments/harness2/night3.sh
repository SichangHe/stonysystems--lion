#!/bin/bash
# After night2.sh: rounds 7 to 12 of Skytable's workload B with 16 client CPUs, so that it has 12 rounds like all others.
X=/ssd1/sichangheagent/lion_parity_exp; S=$X/raw/main_1225/steps; R=$X/raw/client16_1226; export CLIENT_CPUS=16-31
until grep -q '^.* done16$' $S; do pgrep -f harness2/night2.sh > /dev/null || { sleep 5; grep -q ' done16$' $S || exit 1; }; sleep 20; done
rates=$(python3 -c "import json,statistics as s;m=s.median(json.loads(l)['per_s'] for l in open('$R/most_skytable-b.jsonl'));print(','.join(str(int(m*f)) for f in (.4,.6,.8))+',0')")
python3 $X/harness2/run2.py skytable-b $R/skytable-b.jsonl --rates $rates --secs 10 --warm 4 --first 7 --rounds 6 >> $R/log 2>&1
echo "$(date '+%F %T') skytable-b16 rounds 7-12 ended, status $?" >> $S
