#!/bin/sh
set -eu
root=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/weiss-two-root.XXXXXX")
cd "$root"
LC_ALL=C shasum -a 256 -c source.sha256
cp WeissSubsetConvolutionAssoc.lean WeissTwoRootComponents.lean WeissTwoRootInverse.lean "$work/"
cd ../..
LC_ALL=C shasum -a 256 -c "$root/prerequisites.sha256"
while IFS= read -r source; do
  cp "$source" "$work/"
done < "$root/prerequisites.txt"
cd "$work"
export LEAN_PATH="$work${LEAN_PATH:+:$LEAN_PATH}"
for module in Target WeissCensusBasics WeissExecutableCount WeissVertexComponents \
  WeissRootComponentCount WeissSubsetConvolution WeissSubsetConvolutionAssoc \
  WeissTwoRootComponents WeissTwoRootInverse; do
  printf 'Compile %s\n' "$module"
  lean --trust=0 -j1 -DwarningAsError=true -o "$module.olean" "$module.lean"
done
for module in WeissSubsetConvolutionAssoc WeissTwoRootComponents WeissTwoRootInverse; do
  leanchecker "$module"
  printf 'leanchecker %s exit 0\n' "$module"
done
