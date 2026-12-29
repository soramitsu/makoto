#!/bin/sh
# Shared host for the snapshot, transient, prefix and bank proofs.
# The caller supplies a private directory holding generated sources.
set -eu
test "$#" = 5
bin=$1 batch=$2 work=$3 lean=$4 output=$5
here=$(CDPATH='' cd -- "$(dirname "$0")/.." && pwd)
"$bin" plan "$work/inputs" "$work" "$here" >"$work/list"
lean=$(CDPATH='' cd -- "$lean" && pwd -P)
mkdir -- "$output"
out=$(CDPATH='' cd -- "$output" && pwd -P)
mkdir "$out/lean"
while read -r name; do cp "$work/$name.lean" "$out/lean/"; done <"$work/list"
(
    cd "$out/lean"
    export LEAN_PATH="$out/lean" PATH="$lean:$PATH"
    "$lean/lean" --version >"$work/version"
    while read -r name; do
        echo "Checking $name.lean" >&2
        {
            "$lean/lean" -j1 -s65536 -o "$name.olean" "$name.lean"
            "$lean/leanchecker" "$name"
        } >"$name.log" 2>&1 </dev/null
        "$batch" axioms "$work/$name.targets" "$name.log" >"$work/$name.checked" </dev/null
    done <"$work/list"
)
"$bin" report "$work/inputs" "$work" "$out/lean" "$out/report.json"
