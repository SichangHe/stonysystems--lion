#!/bin/bash
# Starts the Pingora proxy of one runtime in front of static-web-server (on released Tokio), loads it with `wrk`, and meanwhile
# fetches files of many sizes and compares them byte by byte. Then stops it with SIGINT, and once more with SIGTERM.
# usage, at the low priority of cpu-run and on CPUs 104-127: smoke_pingora.sh lion|changed|tokio
M=$(dirname "$(readlink -f "$0")"); k=$1; R=/dev/shm/lion_parity_more/run/pingora_$k.$$
mkdir -p "$R/files" "$R/got" && cd "$R" || exit 1
UP=127.0.0.1:12081; AT=127.0.0.1:12080
sizes=(0 1 100 4096 16384 65536 262144 1048576 8388608)
for s in "${sizes[@]}"; do head -c "$s" /dev/urandom >"files/$s.bin"; done
printf -- '---\nversion: 1\nthreads: 4\ngrace_period_seconds: 1\ngraceful_shutdown_timeout_seconds: 2\n' >conf.yaml
pid=; up=; trap 'kill -9 $pid $up 2>/dev/null' EXIT
taskset -c 120-123 "$M/../bin/sws_tokio" -a 127.0.0.1 -p 12081 -d "$R/files" -g error >up.log 2>&1 &
up=$!
start() {
  RUST_LOG=info LISTEN=$AT UPSTREAM=$UP taskset -c 104-107 "$M/bin/pingora_$k" -c conf.yaml >>log 2>&1 &
  pid=$!
  for _ in $(seq 100); do curl -sf -o /dev/null http://$AT/1.bin && return; sleep 0.2; done
  echo "proxy does not answer"; tail log; exit 1
}
stop() {
  local from=$SECONDS; kill -"$1" $pid; for _ in $(seq 100); do kill -0 $pid 2>/dev/null || break; sleep 0.2; done
  kill -0 $pid 2>/dev/null && { echo "did not stop on SIG$1"; exit 1; }
  wait $pid; echo "exit status on SIG$1: $?, after about $((SECONDS - from)) s"; pid=
}
start
grep -m1 '^tokio-on-lion' log
taskset -c 112-119 wrk -t 8 -c 64 -d 20s --latency http://$AT/4096.bin >wrk.out 2>&1 &
load=$!
sleep 1
bad=0; n=0
for round in $(seq 30); do
  for s in "${sizes[@]}"; do
    n=$((n + 1)); curl -sf --max-time 10 -o got/$s http://$AT/$s.bin && cmp -s got/$s files/$s.bin || bad=$((bad + 1))
  done
done
echo "$bad of $n files fetched one by one wrong"
: >got/many; for i in $(seq 200); do echo "url = http://$AT/65536.bin"; echo "output = got/p$i"; done >urls
curl -sf --max-time 60 -Z --parallel-max 50 -K urls
bad=0; for i in $(seq 200); do cmp -s got/p$i files/65536.bin || bad=$((bad + 1)); done
echo "$bad of 200 files fetched 50 at once wrong"
echo "status of an absent file: $(curl -s -o /dev/null -w '%{http_code}' http://$AT/absent)"
kill -0 $load 2>/dev/null && echo "load ran during all checks" || echo "load ended before the checks"
ps -L -o comm= -p $pid | sort | uniq -c
wait $load; grep -E 'Requests/sec|Non-2xx|Socket errors|^ +(50|99)%' wrk.out
stop INT; start; stop TERM
echo "lines with panic or ERROR, by message:"; grep -iE 'panic| ERROR |did not (stop|exit)' log | sed -E 's/^\[[^]]*\] //; s/ context:.*cause: / ... /; s/, status.*//' | sort | uniq -c
echo "requests that the proxy answered: see wrk"; grep "requests in" wrk.out
rm -rf "$R"
