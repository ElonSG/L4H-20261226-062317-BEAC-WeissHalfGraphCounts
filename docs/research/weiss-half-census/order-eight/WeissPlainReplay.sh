#!/bin/sh
set -eu

compile() {
  module=$1
  printf 'Compile %s\n' "$module"
  lean --trust=0 -j1 -DmaxHeartbeats=1800000 -DmaxRecDepth=4096 \
    -DwarningAsError=true -o "$module.olean" "$module.lean"
}

here=$(pwd)
export LEAN_PATH="$here/coverage:$here/exclusion/signed:$here/exclusion:$here${LEAN_PATH:+:$LEAN_PATH}"
for module in WeissVertexComponents WeissRootComponentCount WeissRootRecursion WeissMaskSubsets \
  WeissMaskDP WeissCompactCoverage WeissBitCoverage WeissPackedTargets8 WeissPackedRootDP \
  WeissFastCountTables WeissSubmaskEnum WeissFastSubmaskTables WeissEightClassification \
  WeissPackedRootExample WeissPagedTableCheck WeissPagedBoundary WeissSignedBoundaries
do
  compile "$module"
done
cd coverage
for i in $(seq 0 65); do compile "$(printf 'WeissPackedCoverage%02d' "$i")"; done
compile WeissPackedCover8
cd ../exclusion
for i in $(seq 0 58); do compile "$(printf 'WeissEightBoundaryData%02d' "$i")"; done
cd signed
for i in $(seq 0 32); do compile "$(printf 'WeissEightSigned%02d' "$i")"; done
for i in 0 1 2 3; do compile "WeissEightSignedBatch$i"; done
for i in $(seq 0 12); do compile "$(printf 'WeissEightPageGroup%02d' "$i")"; done
compile WeissEightFinal
leanchecker WeissEightFinal
