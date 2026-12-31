#!/bin/sh
# Check the module tests, the full training and held-out workloads,
# and all 59 timing rows without fixing elapsed times.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
seed=${1:-$here/../../target/toolchain/makoto-seed}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-hidden-check.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
check() {
    sh "$here/hidden-build.sh" "$seed" "$1" "$tmp/$1" "$tmp/$1-tests"
    "$tmp/$1-tests"
    "$tmp/$1" > "$tmp/$1.log"
    awk '!sub(/ +[0-9]+\.[0-9][0-9][0-9] ms$/, "") { exit 1 } { print }' "$tmp/$1.log" > "$tmp/rows"
    cmp "$tmp/rows" "$tmp/expected"
    cat "$tmp/$1.log"
}
cat > "$tmp/expected" <<'ROWS'
Fit 48 graphs, 2 hidden channels, 8 hops, 9 vertices
Fit 48 graphs, 3 hidden channels, 8 hops, 9 vertices
Fit 48 graphs, 4 hidden channels, 8 hops, 9 vertices
Fit 48 graphs, 2 hidden channels, 8 hops, 4096 vertices
Fit 36 graphs, off-diagonal mixing before saturation
ROWS
check graph
for pair in 1,2 2,4 3,6 4,8 4,4; do
    label="${pair%,*} hidden, ${pair#*,} outputs"
    echo "Fit 127 nodes, $label"
    for shape in 'balanced 4095 nodes' 'zigzag depth 262144'; do
        echo "Predict root, $shape, $label"
        echo "Predict all, $shape, $label"
    done
done > "$tmp/expected"
check fold
cat > "$tmp/expected" <<'ROWS'
Fit 32 rings, Root, 3 outputs
Predict 4096 vertices, Root, 3 outputs
Fit 32 rings, Nodes, 3 outputs
Predict 4096 vertices, Nodes, 3 outputs
Fit tree, 2 hidden channels
Predict tree depth 262144, 2 hidden channels
Fit tree, 3 hidden channels
Predict tree depth 262144, 3 hidden channels
Fit tree, 4 hidden channels
Predict tree depth 262144, 4 hidden channels
ROWS
check outputs
for copies in 1 4; do
    echo "Fit 32 rings, 0 or $copies copies"
    for n in 0 4096 2048; do
        echo "Predict 4096 vertices, $((copies*n)) output rows"
    done
    echo "Fit 32 chains, 0 or $copies copies"
    echo "Predict depth 4096, $((copies*2047)) output rows"
    echo "Predict depth 262144, $((copies*131071)) output rows"
done > "$tmp/expected"
check length
cat > "$tmp/expected" <<'ROWS'
Fit 48 eight-hop graphs of 9 vertices
Fit 48 eight-hop graphs of 1024 vertices
Fit 48 eight-hop graphs of 4096 vertices
Fit 48 eight-hop graphs with attributes
Predict 262144 linked tree nodes
ROWS
check structured
