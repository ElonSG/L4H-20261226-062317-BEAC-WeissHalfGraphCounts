#!/bin/sh
set -eu

source_dir=$(pwd)
LC_ALL=C shasum -a 256 -c source.sha256
work=$(mktemp -d "${TMPDIR:-/tmp}/weiss-gluing.XXXXXX")
printf 'Replay directory %s\n' "$work"
cp WeissInterfaceReachability.lean WeissThreeTerminalStates.lean WeissThreeTerminalRestriction.lean \
  WeissThreeTerminalCount.lean "$work/"
cd "$work"
export LEAN_PATH="$work${LEAN_PATH:+:$LEAN_PATH}"
for module in WeissInterfaceReachability WeissThreeTerminalStates WeissThreeTerminalRestriction \
  WeissThreeTerminalCount; do
  printf 'Compile %s\n' "$module"
  lean --trust=0 -j1 -DmaxHeartbeats=1800000 -DmaxRecDepth=4096 \
    -DwarningAsError=true -o "$module.olean" "$module.lean"
  leanchecker "$module"
  printf 'leanchecker %s exit 0\n' "$module"
done
cd "$source_dir"
LC_ALL=C shasum -a 256 -c source.sha256
