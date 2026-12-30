#!/bin/sh
set -eu

if [ "$#" -ne 1 ]; then
  printf '%s\n' 'usage: sh replay-gluing-catalogue.sh directory-with-pinned-graph6-files' >&2
  exit 2
fi
source_dir=$(pwd)
data_dir=$(cd "$1" && pwd)
(cd "$data_dir" && LC_ALL=C shasum -a 256 -c "$source_dir/catalogue-inputs.sha256")
work=$(mktemp -d "${TMPDIR:-/tmp}/weiss-gluing-rust.XXXXXX")
rustc --edition=2021 -D warnings -C opt-level=3 -C overflow-checks=yes \
  assess-three-terminal-gluing.rs -o "$work/assess-three-terminal-gluing"
"$work/assess-three-terminal-gluing" "$data_dir/half_n_le_10.g6" "$data_dir/half_n11_deg2.g6" \
  "$data_dir/half_n11_mindeg3.g6" "$data_dir/half_n12_example.g6" > "$work/result.log"
cmp "$work/result.log" three-terminal-gluing.log
cat "$work/result.log"
