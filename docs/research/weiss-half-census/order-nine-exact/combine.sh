#!/bin/sh
set -eu

here=$(pwd)
test -f "$here/WeissNineFinal.lean"
test -f "$here/order.txt"

while IFS= read -r module; do
  case "$module" in
    WeissNineRoster*|WeissNinePage*|WeissNinePackedPage*)
      test -f "$module.olean"
      ;;
  esac
done < "$here/order.txt"

lean --trust=0 -j1 -DmaxHeartbeats=1800000 -DmaxRecDepth=4096 \
  -DwarningAsError=true -o WeissNineFinal.olean WeissNineFinal.lean
leanchecker WeissNineFinal
printf '%s\n' 'leanchecker WeissNineFinal exit 0'
