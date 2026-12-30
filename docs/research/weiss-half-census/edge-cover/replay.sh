#!/bin/sh
set -eu

if [ "$#" -ne 1 ]; then
  printf '%s\n' 'usage: sh replay.sh path-to-pinned-topic-checkout' >&2
  exit 2
fi
topic=$(cd "$1" && pwd)
census="$topic/docs/research/weiss-half-census"
source_dir=$(pwd)
scratch=$(mktemp -d "${TMPDIR:-/tmp}/weiss-matching.XXXXXX")
printf 'Replay directory %s\n' "$scratch"
while IFS= read -r module; do
  case "$module" in
    Target) cp "$topic/lean/targets/proposition/Target.lean" "$scratch/" ;;
    WeissCensusBasics|WeissExecutableCount|WeissIsomorphism|WeissVertexComponents|\
    WeissRootComponentCount|WeissRootRecursion|WeissMaskSubsets|WeissMaskDP)
      cp "$census/$module.lean" "$scratch/" ;;
    *) cp "$source_dir/$module.lean" "$scratch/" ;;
  esac
done < modules.txt
cd "$scratch"
LC_ALL=C shasum -a 256 -c "$source_dir/inputs.sha256"
export LEAN_PATH="$scratch${LEAN_PATH:+:$LEAN_PATH}"
while IFS= read -r module; do
  printf 'Compile %s\n' "$module"
  lean --trust=0 -j1 -DmaxHeartbeats=1800000 -DmaxRecDepth=4096 \
    -DwarningAsError=true -o "$module.olean" "$module.lean"
  leanchecker "$module"
  printf 'leanchecker %s exit 0\n' "$module"
done < "$source_dir/modules.txt"
