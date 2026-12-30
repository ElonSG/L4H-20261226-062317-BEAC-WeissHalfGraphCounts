#!/bin/sh
set -eu
root=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/weiss-13-witness.XXXXXX")
cd "$root"
LC_ALL=C shasum -a 256 -c source.sha256
cp ./*.lean "$work/"
cd ../..
LC_ALL=C shasum -a 256 -c "$root/prerequisites.sha256"
while IFS= read -r source; do
  cp "$source" "$work/"
done < "$root/prerequisites.txt"
cd "$work"
export LEAN_PATH="$work${LEAN_PATH:+:$LEAN_PATH}"
compile() {
  module=$1
  printf 'Compile %s\n' "$module"
  lean --trust=0 -j1 -DmaxHeartbeats=1800000 -DmaxRecDepth=4096 \
    -DwarningAsError=true -o "$module.olean" "$module.lean"
}
while IFS= read -r source; do
  module=${source##*/}
  compile "${module%.lean}"
done < "$root/prerequisites.txt"
while IFS= read -r module; do
  compile "$module"
  leanchecker "$module"
  printf 'leanchecker %s exit 0\n' "$module"
done < "$root/modules.txt"
