#!/bin/bash
# Each made-up program once in each variant, one second each, to see that they work. usage: try.sh CPUS (8 of them)
B=/ssd1/sichangheagent/lion_parity_exp/more_programs/bin; C="wake=direct,locked=1,calm=1,global=0"
for w in "wait 200 1" "memory 0 256 1" "memory 128 256 1" "pair 1 1" "pair 64 1"; do
  for v in "0 0" "0 1" "1 0" "1 1"; do set -- $1 $v
    echo "lion waker=$2 slot=$3 $(LION_TRIAL_WAKERS_QUEUE=$2 LION_TRIAL_SLOT=$3 timeout 20 taskset -c $1 $B/made_up_lion $w 2>/dev/null || echo FAILED $?)"
    echo "chan waker=$2 slot=$3 $(TOKIO_QUEUES=$C,workers=$((1 - $2)),lifo=$3 timeout 20 taskset -c $1 $B/made_up_changed $w || echo FAILED $?)"
  done; echo "tokio                $(timeout 20 taskset -c $1 $B/made_up_tokio $w || echo FAILED $?)"
done
