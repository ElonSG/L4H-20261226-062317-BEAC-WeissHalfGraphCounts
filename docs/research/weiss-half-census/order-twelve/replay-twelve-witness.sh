#!/bin/sh
set -eu

root=$(pwd)
LC_ALL=C shasum -a 256 -c source.sha256
work=$(mktemp -d "${TMPDIR:-/tmp}/weiss-twelve-witness.XXXXXX")
printf 'Replay directory %s\n' "$work"
cp WeissPackedExtensionCount.lean WeissOrderTwelvePackedCatalogueWitness.lean "$work/"
cd "$work"
export LEAN_PATH="$work${LEAN_PATH:+:$LEAN_PATH}"
for module in WeissPackedExtensionCount WeissOrderTwelvePackedCatalogueWitness; do
  printf 'Compile %s\n' "$module"
  lean --trust=0 -j1 -DmaxHeartbeats=1800000 -DmaxRecDepth=4096 \
    -DwarningAsError=true -o "$module.olean" "$module.lean"
  leanchecker "$module"
  printf 'leanchecker %s exit 0\n' "$module"
done
cd "$root"
LC_ALL=C shasum -a 256 -c source.sha256
