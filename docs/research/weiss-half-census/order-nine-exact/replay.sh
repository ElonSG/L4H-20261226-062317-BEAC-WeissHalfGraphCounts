#!/bin/sh
set -eu

if [ "$#" -ne 3 ]; then
  printf '%s\n' "usage: sh replay.sh first-page exclusive-last-page jobs" >&2
  exit 2
fi

first=$1
last=$2
jobs=$3
if [ "$first" -lt 0 ] || [ "$first" -ge "$last" ] || [ "$last" -gt 97 ] ||
   [ "$jobs" -le 0 ]; then
  printf '%s\n' "invalid page range or job count" >&2
  exit 2
fi

compile() {
  module=$1
  printf 'Compile %s\n' "$module"
  /usr/bin/time -p lean --trust=0 -j1 -DmaxHeartbeats=1800000 -DmaxRecDepth=4096 \
    -DwarningAsError=true -o "$module.olean" "$module.lean"
  printf 'Verified %s\n' "$module"
}

lane() {
  p=$((first + $1))
  while [ "$p" -lt "$last" ]; do
    index=$(printf '%02d' "$p")
    roster="WeissNineRoster$index"
    first_part="WeissNinePage${index}Part00"
    second_part="WeissNinePage${index}Part01"
    joined="WeissNinePackedPage$index"
    compile "$roster"
    compile "$first_part"
    compile "$second_part"
    compile "$joined"
    p=$((p + jobs))
  done
}

n=0
pids=
while [ "$n" -lt "$jobs" ]; do
  lane "$n" > "replay-${first}-${last}-lane-${n}.log" 2>&1 &
  pids="$pids $!"
  n=$((n + 1))
done
status=0
for pid in $pids; do
  if wait "$pid"; then
    printf 'Lane process %s exit 0\n' "$pid"
  else
    failure=$?
    printf 'Lane process %s exit %s\n' "$pid" "$failure" >&2
    status=$failure
  fi
done
exit "$status"
