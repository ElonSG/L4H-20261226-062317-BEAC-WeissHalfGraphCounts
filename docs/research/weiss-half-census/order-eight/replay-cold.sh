#!/bin/sh
set -eu

root=$1
compile() {
  m=$1
  printf 'Compile %s\n' "$m"
  /usr/bin/time -p lean --trust=0 -j1 -DmaxHeartbeats=1800000 -DmaxRecDepth=4096 \
    -DwarningAsError=true -o "$m.olean" "$m.lean"
}
check() {
  /usr/bin/time -p leanchecker "$1"
  printf 'leanchecker %s exit 0\n' "$1"
}
compile_lane() {
  prefix=$1
  start=$2
  last=$3
  for i in $(seq "$start" 3 "$last"); do compile "$(printf '%s%02d' "$prefix" "$i")"; done
}
run_three() {
  log=$1
  prefix=$2
  last=$3
  compile_lane "$prefix" 0 "$last" > "$root/$log-0.log" 2>&1 & p0=$!
  compile_lane "$prefix" 1 "$last" > "$root/$log-1.log" 2>&1 & p1=$!
  compile_lane "$prefix" 2 "$last" > "$root/$log-2.log" 2>&1 & p2=$!
  s0=0; s1=0; s2=0
  wait "$p0" || s0=$?
  wait "$p1" || s1=$?
  wait "$p2" || s2=$?
  printf '%s lanes exited %s %s %s\n' "$log" "$s0" "$s1" "$s2"
  test "$s0$s1$s2" = 000
}

lean --version
git -C .lake/packages/mathlib rev-parse HEAD
proof="$root/proof"
earlier="$root/prerequisites"
export LEAN_PATH="$proof/coverage:$proof/exclusion/signed:$proof/exclusion:$proof:$earlier${LEAN_PATH:+:$LEAN_PATH}"
cd "$earlier"
for m in Target WeissCensusBasics WeissExecutableCount WeissExecutableSmall WeissIsomorphism WeissVertexExtension WeissIsoCompute WeissFastConnectivity WeissExtensionCertificate WeissLayersFive WeissSixCoverage WeissHalfMonotone WeissHalfBounds WeissLabelConnectivity WeissBranchCount WeissSevenCoverage; do compile "$m"; done
cd "$proof"
for m in WeissVertexComponents WeissRootComponentCount WeissRootRecursion WeissMaskSubsets WeissMaskDP WeissCompactCoverage WeissBitCoverage WeissPackedTargets8 WeissPackedRootDP WeissFastCountTables WeissSubmaskEnum WeissFastSubmaskTables WeissEightClassification WeissPackedRootExample WeissPagedTableCheck WeissPagedBoundary WeissSignedBoundaries; do compile "$m"; done
cd coverage
run_three coverage WeissPackedCoverage 65
compile WeissPackedCover8
check WeissPackedCover8
cd ../exclusion
run_three boundary WeissEightBoundaryData 58
cd signed
run_three sign WeissEightSigned 32
for i in 0 1 2 3; do compile "WeissEightSignedBatch$i"; done
run_three page WeissEightPageGroup 12
compile WeissEightFinal
check WeissEightFinal
cd "$proof"
LC_ALL=C shasum -a 256 -c source.sha256
printf '%s\n' 'Independent cold replay exit 0'
