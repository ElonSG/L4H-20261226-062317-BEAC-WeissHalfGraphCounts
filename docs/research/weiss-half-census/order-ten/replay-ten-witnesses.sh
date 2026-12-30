#!/bin/sh
set -eu

here=$(pwd)
export LEAN_PATH="$here${LEAN_PATH:+:$LEAN_PATH}"
compile() {
  module=$1
  printf 'Compile %s\n' "$module"
  /usr/bin/time -p lean --trust=0 -j1 -DmaxHeartbeats=1800000 -DmaxRecDepth=4096 \
    -DwarningAsError=true -o "$module.olean" "$module.lean"
}
for module in WeissSubsetConvolution WeissExtensionConvolution WeissSubmaskList \
  WeissExtensionInverseCheck WeissNeighborhoodTransform WeissNeighborhoodRows \
  WeissExtensionBatchCheck WeissPackedDigit WeissTernaryIndex WeissPackedInverse
do
  compile "$module"
done
compile WeissTenPackedWitnessCore
compile WeissTenDistinct
for i in 0 1 2 3 4 5 6 7 8 9 10 11; do compile "WeissTenPackedWitness$i"; done
compile WeissTenAllPackedFinal
leanchecker --verbose WeissTenAllPackedFinal
printf '%s\n' 'leanchecker WeissTenAllPackedFinal exit 0'
