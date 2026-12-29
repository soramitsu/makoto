#!/bin/sh
# Golden hashes use the independent solver-term reader and Lean printer.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
if [ "$#" = 0 ]; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    bin=$tmp/target/debug/effect_terms
else
    bin=$1
fi
cd "$tmp"
reject() {
    if "$bin" "$@" > out 2> err || [ -s out ]; then
        echo "unexpected acceptance of $*" >&2
        exit 1
    fi
    grep -q 'invalid effect' err
}
matches() {
    test "$(shasum -a 256 "$1" | cut -d' ' -f1)" = "$2"
}
logic=$here/../EffectLogic.lean
pair=$here/Pair.lean.in
"$bin" observe "$here/traces.json" > observations
matches observations 5763d5defc961b23c83398692984c3737af98d1abadbeace087d985079ea95c9
"$bin" modules observations "$logic" "$pair" > modules
matches modules 4d51c85802eeecf6df67f19d56e528a9041e502970ffb0a9c2798ef79ee7f85f
jq -c '.[3] |= reverse' observations > reordered
"$bin" modules reordered "$logic" "$pair" > reordered-modules
cmp modules reordered-modules
# Equal vector lanes must get separate argument slots. The deliberately
# different vector seeds exercise abstraction only. Render just the
# separate high-bit identity, whose proof uses multiplication.
"$bin" observe "$here/lanes.json" > lanes
matches lanes 255f45783a982e8834106890fa55fec9801d28e39e9df51b7bdce8aba727f846
jq -c '.[0][0:1]' lanes > high
"$bin" pairs high "$pair" > high.lean
matches high.lean 917cc13e7bffa275ca68ca2a58c5770da724321c78b4fa266d979061dc16e081

# Decisions, shared symbolic guards, helper identity, concrete values,
# argument sorts, malformed DAG edges and missing successors.
for change in \
    '.[0][2][0][0]=[]' \
    '.[0][2][0][3][0][0]=2' \
    '.[0][2][0][3][1][0][0]="Y_read"' \
    '.[0][2][0][3][1][0][1]=19' \
    '.[0][2][0][3][1][0][1]=[0]' \
    '.[0][2][0][2][1][0][1]=[0] | .[0][2][0][3][1][0][1]=[2]' \
    '.[0][2][0][2][1]=[] | .[0][2][0][3][1]=[]' \
    '.[0][2][0][3][1] |= .[1:]' \
    '.[0][2][0][1][2][5]=[2,1]' \
    '.[0][2]+=[.[0][2][0]]' \
    '.[0][2] |= .[1:]' \
    '.[0][2][0][0]=[] | .[0][2][0][2][0]=[] | .[0][2][0][3][0]=[]'; do
    jq -c "$change" "$here/traces.json" > bad
    reject observe bad
done
for change in \
    '.[1][2][0][1][5][3]=42' \
    '.[1][2][0][1][4][2]="other"'; do
    jq -c "$change" "$here/lanes.json" > bad
    reject observe bad
done

# Widths, operand indices, literal limits, proof arguments, requests,
# the declared event vocabulary and every routine in the table.
for change in \
    '.[0][0][0][0][1]=0' \
    '.[0][0][0][0][1]=129' \
    '.[0][0][0][0][2]=1' \
    '.[0][0][0][1][2]=-1' \
    '.[0][0][0][2][3]=2' \
    '.[0][1][0][1][2]=[60]' \
    '.[0][1][1]=[0,2]' \
    '.[0][2][0][1][2]=[4,4]' \
    '.[0][2][0][6][4]=4' \
    '.[2] |= del(.X_read)' \
    '.[3][0][2][1][1][0][0]="unknown"' \
    '.[3][0][1][0]=-1' \
    '.[3] |= map(select(.[0]!=1))'; do
    jq -c "$change" observations > bad
    reject modules bad "$logic" "$pair"
done
echo 'Matched 50 paths, 13 observed patterns, nine Lean modules, high-bit and lane controls and 27 refusals.'
