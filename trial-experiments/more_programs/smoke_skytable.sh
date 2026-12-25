#!/bin/bash
# Starts `skyd` of one runtime, loads it with `sky-bench`, and meanwhile writes, updates and reads back keys with known values
# over `skysh`. Then stops it with SIGTERM, starts it again and reads the keys once more.
# usage, at the low priority of cpu-run and on CPUs 104-127: smoke_skytable.sh lion|changed|tokio
M=$(dirname "$(readlink -f "$0")"); k=$1; R=/dev/shm/lion_parity_more/run/skytable_$k.$$
mkdir -p "$R" && cd "$R" || exit 1
PW=benchmark-only-password; EP=tcp@127.0.0.1:12003; N=200
pid=; trap '[[ $pid ]] && kill -9 $pid 2>/dev/null' EXIT
start() {
  taskset -c 104-107 "$M/bin/skytable_$k" --mode dev --auth-plugin pwd --auth-root-password $PW --endpoint $EP >>log 2>&1 &
  pid=$!
  for _ in $(seq 100); do q 'sysctl report status' >/dev/null 2>&1 && return; sleep 0.2; done
  echo "server does not answer"; tail log; exit 1
}
q() { timeout 20 "$M/bin/skysh_tokio" --endpoint $EP --user root --password $PW --eval "$1" 2>&1; }
stop() {
  kill -TERM $pid; for _ in $(seq 150); do kill -0 $pid 2>/dev/null || break; sleep 0.2; done
  kill -0 $pid 2>/dev/null && { echo "did not stop on SIGTERM"; exit 1; }
  wait $pid; echo "exit status on SIGTERM: $?"; pid=
}
export -f q; export M PW EP
# Each runs on 8 keys at once: a login takes long, as the password is hashed.
each_key() { seq $N | xargs -P 8 -I{} bash -c "$1" _ {}; }
read_back() {
  local good=$(each_key '[[ $(q "select v from chk.kv where k = \"key$1\"") == $(($1 * 7 + 1)) ]] && echo ok' | grep -c ok)
  echo "$1: $((N - good)) of $N keys wrong"
}
start
grep -m1 '^tokio-on-lion' log
q 'create space chk'; q 'create model chk.kv(k: string, v: uint64)'
# Rounds of load until the keys are checked.
load() {
  while :; do
    taskset -c 112-119 "$M/bin/skybench_tokio" --endpoint $EP --password $PW --threads 8 --connections 64 --rowcount 200000 >bench 2>&1
    s=$?; echo "sky-bench status $s" >>rounds; [[ $s != 0 || -e checked ]] && return
  done
}
load & loader=$!
sleep 2
each_key 'q "insert into chk.kv(\"key$1\", $(($1 * 7)))" >/dev/null; q "update chk.kv set v += 1 where k = \"key$1\"" >/dev/null'
read_back "under load"
kill -0 $loader 2>/dev/null && echo "load ran during all checks" || echo "load ended before the checks"
touch checked; wait $loader; sort rounds | uniq -c; grep -E "^Throughput \(full\)|99% <=" bench | grep -v Server
ps -L -o comm= -p $pid | sort | uniq -c
q 'select v from chk.kv where k = "key1"'; q 'select v from chk.kv where k = "absent"'
stop; start; read_back "after restart"; stop
grep -ciE 'panic|\berror\b' log; grep -iE 'panic|\berror\b' log | head -5; grep -E 'tokio-on-lion|received|goodbye' log | head
rm -rf "$R"
