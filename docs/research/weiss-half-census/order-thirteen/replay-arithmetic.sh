#!/bin/sh
set -eu
root=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/weiss-count.XXXXXX")
cd "$root"
rustc --edition=2021 -D warnings -O -C overflow-checks=yes verify-half.rs -o "$work/verify-half"
"$work/verify-half" candidate.g6 > "$work/partition-count.log"
cmp partition-count.log "$work/partition-count.log"
BEAC_GLUING_SOURCE="$root/../three-terminal-gluing/assess-three-terminal-gluing.rs" \
  rustc --edition=2021 -D warnings -O -C overflow-checks=yes verify-thirteen-candidate.rs \
    -o "$work/verify-thirteen-candidate"
"$work/verify-thirteen-candidate" candidate.g6 > "$work/direct-recurrence.log"
cmp direct-recurrence.log "$work/direct-recurrence.log"
cat "$work/partition-count.log"
