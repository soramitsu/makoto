#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    bin=$tmp/target/debug/scratch_programs
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$tmp"
run() {
    "$bin" "$1" "$2" "$here/layout.json" "$here/signatures.json" "$here/headers.json" >output 2>errors
}
# The original static checker produced these events from the same C,
# identifiers and flattened statements. Path-dependent errors are tested
# separately by scratch_paths.
run bodies "$here/input.json"
jq -Sc . output >sorted
cmp "$here/events.json" sorted
edit() {
    jq -c "$1" "$here/input.json" >changed
    rc=0
    run bodies changed || rc=$?
    test "$rc" = 1
    test ! -s output
    grep -Fq "$2" errors
}
edit '.[0][3] |= .[1:]' 'missing or repeated RECREATE'
edit '.[0][3] += [.[0][3][0]]' 'missing or repeated RECREATE'
edit '.[0][3][0][1][1] = "RECREATE:lbits"' 'wrong managed types'
edit '.[0][3][0][1][2][0][1] = "other"' 'unbound scratch address'
edit '.[0][3][1][1][1] = "undefined_int"' 'unknown signature'
run nofold changed
jq -Sc . output >sorted
cmp "$here/events.json" sorted
edit '.[0][3][6][1][2][2][1] = "i"' 'shared managed actuals'
edit '.[0][3][6][1][1] = "zexecute_unknown"' 'unknown signature'
edit '.[0][3][6][1][2][1][1] = "j"' 'wrong managed types'
edit '.[0][3][7][1][1] = "j"' 'managed C value used outside helper'
edit '.[1][3][1][1] = "y.field"' 'unmanaged copy to cell'
edit '.[1][3][2][1][2][0][1] = "a"' 'write to borrowed cell'
edit '.[1][3][3][1][2][2][1] = "sum"' 'unsafe overlapping arguments'
edit '.[1][3][4][1][2][2][1] = "sum"' 'unsafe overlapping arguments'
edit '.[1][3][4][1][1] = "sub_int"' 'unsafe overlapping arguments'
edit '.[1][3][5][2] = "struct:ztuple_z8z5bvzCz0z5bvz9"' 'invalid declaration'
edit '.[1][3][9][1][2][1][1] = "p.ztup3"' 'invalid tuple access'
edit '.[1][3][9][1][2][1][1] = "y.field"' 'unexpected direct access'
edit '.[1][3][9][1][2][1] = .[1][3][4][1]' 'nested destination'
edit '.[1][2] |= map(if .=="zFPCRType" then "zAccessDescriptor" else . end)' 'incorrect shadow type'
edit '.[1][2] |= map(if .=="fp" then "other" else . end)' 'missing struct declaration'
edit '.[1][2] |= .[:-1]+["fp","<end>"]' 'out of scope local'
edit '.[1][2] |= .[:-2]+["lbits","y",";","}","<end>"]' 'managed cell is shadowed'
echo 'Matched the original typed events, checked no-fold handling and rejected 22 altered programs.'
