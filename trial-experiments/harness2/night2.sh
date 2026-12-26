#!/bin/bash
# Skytable with a load generator on 16 CPUs (16-31) instead of 8, which were too slow at 80% load. Workload A 12 rounds, then B again 6 rounds.
X=/ssd1/sichangheagent/lion_parity_exp; O=$X/raw/main_1225; R=$X/raw/client16_1226; export CLIENT_CPUS=16-31
sha256sum $X/more_programs/bin/* > $R/binaries.sha256
say() { echo "$(date '+%F %T') $*" >> $O/steps; }
say "start with 16 client CPUs"
cp $X/raw/more_1225/most_skytable-b.jsonl $R/ # the same rates as before for B
$X/harness2/main2.sh skytable-a $R 12 >> $R/log 2>&1; say "skytable-a16 ended, status $?"
$X/harness2/main2.sh skytable-b $R 6 >> $R/log 2>&1; say "skytable-b16 ended, status $?"
say done16
