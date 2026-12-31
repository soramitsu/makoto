#!/bin/sh
# Compile the checked import order and validate each dependency report
# before checking the complete set of requested axiom reports.
set -eu
test "$#" = 5
work=$1 out=$2 tools=$3 projection=$4 schedule=$5
here=$(CDPATH='' cd -- "$(dirname "$0")/.." && pwd -P)
"$projection" proof-stage "$work/sources" "$out" >"$work/order"
cd "$out"
export LEAN_PATH="$out" PATH="$tools:$PATH"
"$tools/lean" --version >"$work/version"
while IFS= read -r name; do
    echo "Checking $name.lean" >&2
    {
        "$tools/lean" -j1 -s65536 -o "$name.olean" "$name.lean" </dev/null
        "$tools/leanchecker" "$name" </dev/null
    } >"$name.log" 2>&1
    printf '%s' "$name" >"$work/name"
    "$schedule" proof "$here/lean_schedule/dependencies.json" "$work/name" "$name.log" >/dev/null
done <"$work/order"
"$projection" proof-check "$work/sources" "$work/prints" "$out"
