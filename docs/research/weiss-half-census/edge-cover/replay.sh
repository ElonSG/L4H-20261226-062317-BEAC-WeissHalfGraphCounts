#!/bin/sh
set -eu

if [ "$#" -ne 1 ]; then
  printf '%s\n' 'usage: sh replay.sh path-to-pinned-topic-checkout' >&2
  exit 2
fi
topic=$(cd "$1" && pwd)
source_dir=$(pwd)
scratch=$(mktemp -d "${TMPDIR:-/tmp}/weiss-degree.XXXXXX")
printf 'Replay directory %s\n' "$scratch"
cp "$topic/lean/targets/proposition/Target.lean" "$scratch/"
cp "$topic/docs/research/weiss-half-census/WeissCensusBasics.lean" \
  "$topic/docs/research/weiss-half-census/WeissExecutableCount.lean" "$scratch/"
cp "$source_dir/WeissEdgeCoverBound.lean" "$source_dir/WeissHalfEdgeCover.lean" \
  "$source_dir/WeissEdgeCoverMerge.lean" "$source_dir/WeissSubcubicTenReduction.lean" \
  "$source_dir/WeissNoSubcubicTen.lean" "$scratch/"
cd "$scratch"
LC_ALL=C shasum -a 256 -c "$source_dir/inputs.sha256"
export LEAN_PATH="$scratch${LEAN_PATH:+:$LEAN_PATH}"
for module in Target WeissCensusBasics WeissExecutableCount WeissEdgeCoverBound WeissHalfEdgeCover \
  WeissEdgeCoverMerge WeissSubcubicTenReduction WeissNoSubcubicTen; do
  printf 'Compile %s\n' "$module"
  lean --trust=0 -j1 -DmaxHeartbeats=1800000 -DmaxRecDepth=4096 \
    -DwarningAsError=true -o "$module.olean" "$module.lean"
  leanchecker "$module"
  printf 'leanchecker %s exit 0\n' "$module"
done
