#!/bin/bash
# Why is Lion's tail long in static-web-server? Changed Tokio without its pause after 128 operations (sws_nopause), and with a worker
# that hands the sockets over early, against changed Tokio and Lion. At 60% load, with all files and with those up to 40 KB only, 6 rounds of 5 s.
X=/ssd1/sichangheagent/lion_parity_exp; O=$X/raw/cause_1225; cd /dev/shm/lion_parity_more/cause; export FIRST_CPU=112 CLIENT_CPUS=120-127
A=lion,tokio-changed,tokio-changed+nopause,tokio-changed+handoff,tokio
python3 $X/harness2/run_cause.py sws $O/all6.jsonl --rates 6657 --warm 1 --secs 5 --arms $A --rounds 6
python3 $X/harness2/run_cause.py sws-small $O/small6.jsonl --rates 9872 --warm 1 --secs 5 --arms $A --rounds 6
