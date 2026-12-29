#!/bin/sh
# Compile once and withhold the batch until every fixture has been checked.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/s1-inputs.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cp -R "$here/src" "$here/Kamotsu.toml" "$tmp/"
"${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
if [ "$#" = 0 ]; then
    for family in Array Cross Multi Chain Forest Grid Nest Weighted Interleave Dispatch Blend \
        DualMix SplitMix FrameLoop SignedTree WideMix MultiFrame ScatterMix Woven; do
        set -- "$@" "$here/fixtures/$family.json"
    done
fi
{
    printf '['
    separator=
    for fixture do
        printf '%s' "$separator"
        "$tmp/target/debug/s1_inputs" "$fixture"
        separator=,
    done
    printf ']\n'
} > "$tmp/batch"
cat "$tmp/batch"
