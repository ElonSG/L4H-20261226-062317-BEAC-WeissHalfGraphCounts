#!/bin/sh
set -eu

here=$(pwd)
export LEAN_PATH="$here${LEAN_PATH:+:$LEAN_PATH}"
for module in WeissCutVertex WeissStrictMonotonicity; do
  printf 'Compile %s\n' "$module"
  /usr/bin/time -p lean --trust=0 -j1 -DmaxHeartbeats=1800000 -DmaxRecDepth=4096 \
    -DwarningAsError=true -o "$module.olean" "$module.lean"
  /usr/bin/time -p leanchecker "$module"
  printf 'leanchecker %s exit 0\n' "$module"
done
