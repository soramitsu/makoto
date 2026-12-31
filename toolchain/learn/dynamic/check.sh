#!/bin/sh
# check.sh [SEED [MAKOTOC [FEATURES TESTS]]]
# Recompute the training rows, then run the generated code on the original
# arguments. A successful lowering alone says nothing about the reductions.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd "$here/../../.." && pwd -P)
seed=${1:-$root/target/toolchain/makoto-seed}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/learn-features.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
case $# in
    0|1) KEEP="$tmp/front" sh "$root/toolchain/front/check.sh" "$seed" makotoc
         front=$tmp/front/makotoc ;;
    2|4) front=$2 ;;
    *) exit 2 ;;
esac
if [ "$#" = 4 ]; then
    features=$3
    tests=$4
else
    features=$tmp/features
    tests=$tmp/tests
    sh "$here/build.sh" "$seed" "$features" "$tests"
fi
"$tests"
mkdir "$tmp/std" "$tmp/package" "$tmp/package/src"
cp "$root/std/intrinsics.spec.mkt" "$tmp/std/"
cp "$here/fixture.toml" "$tmp/package/Kamotsu.toml"
src=$tmp/package/src/main.mkt
compile() {
    "$front" emit-core --std "$tmp/std" "$tmp/package" > "$1"
}
reject() {
    rc=0
    "$features" "$@" > "$tmp/out" 2> "$tmp/err" || rc=$?
    if [ "$rc" != 1 ] || [ -s "$tmp/out" ] || ! grep -q '^learn-features:' "$tmp/err"; then
        echo "unexpected feature result ($rc) for $*" >&2
        exit 1
    fi
}
check() {
    shape=$1 type=$2 width=$3
    stem=$tmp/$shape-$type
    "$features" --examples "$shape" "$type" > "$stem.json"
    "$features" --rows "$shape" "$type" "$stem.json" > "$stem.rows"
    jq -e --argjson width "$width" '(.names|length) == $width and
        (.bounds|length) == $width and all(.rows[]; length == $width)' "$stem.rows" >/dev/null
    if [ "$shape" = graph ]; then
        jq -e '(.rows|length) == 32 and .rows[0][0:2] == [1,0]' "$stem.rows" >/dev/null
    else
        jq -e --argjson lo "$4" --argjson hi "$5" '(.rows|length) == 24 and
            all(.rows[0][]; . == 0) and .rows[1][3] == $lo and .rows[2][4] == $hi' "$stem.rows" >/dev/null
    fi
    "$features" --source "$shape" "$type" > "$src"
    compile "$stem.core"
    "$features" --check "$shape" "$type" "$stem.core" "$stem.json" > "$tmp/out"
    test ! -s "$tmp/out"
}
check slice i16 16 -32768 32767
cp "$src" "$tmp/slice.mkt"
check vector i8 16 -128 127
check slice bool 16 0 1
check slice u32 15 0 4294967295
check graph i8 8
check graph bool 8
check graph i32 6

# Replay the variable-length inputs shipped with the example package.
for shape in slice graph; do
    data=sequences
    if [ "$shape" = graph ]; then data=graphs; fi
    "$features" --source "$shape" u8 > "$src"
    compile "$tmp/$shape-u8.core"
    "$features" --check "$shape" u8 "$tmp/$shape-u8.core" "$root/examples/learn-shapes/$data.json"
done

# Check the built-in sampling path and caller-supplied inputs independently.
"$features" --rows slice i16 > "$tmp/generated"
cmp "$tmp/generated" "$tmp/slice-i16.rows"
"$features" --check graph bool "$tmp/graph-bool.core"

# Large batches preserve duplicate observations, their order and the
# original input identity. Refuse the whole batch on the next extra row.
for pair in 'slice i16' 'graph i8'; do
    shape=${pair% *}
    type=${pair#* }
    stem=$tmp/$shape-$type
    jq -c '[range(4096) as $i | .[$i % length]]' "$stem.json" > "$tmp/batch"
    "$features" --rows "$shape" "$type" "$tmp/batch" > "$tmp/large"
    jq -e --slurpfile ref "$stem.rows" '
        $ref[0] as $small | .rows as $rows |
        .input_digest != $small.input_digest and .names == $small.names and .bounds == $small.bounds and
        ($rows|length) == 4096 and all(range(4096); . as $i |
            $rows[$i] == $small.rows[$i % ($small.rows|length)])' "$tmp/large" >/dev/null
    jq -c '. + [.[0]]' "$tmp/batch" > "$tmp/excess"
    reject --rows "$shape" "$type" "$tmp/excess"
done

# The per-row length and aggregate limit are both inclusive.
jq -nc '[range(64) | [range(4096) | 0]]' > "$tmp/batch"
"$features" --rows slice i8 "$tmp/batch" > "$tmp/large"
jq -e '(.rows|length) == 64 and all(.rows[]; .[0] == 4096 and .[15] == 4096)' "$tmp/large" >/dev/null
jq -c '. + [[0]]' "$tmp/batch" > "$tmp/excess"
reject --rows slice i8 "$tmp/excess"

printf '%s\n' '[[],[-32768,32767],[1,2,3,4],[1,3,2,4],[1,2,3,4]]' > "$tmp/inputs"
"$features" --check slice i16 "$tmp/slice-i16.core" "$tmp/inputs"
"$features" --rows slice i16 "$tmp/inputs" > "$tmp/rows"
jq -e '.names[8] == "drops" and .rows[2] == .rows[4] and
    .rows[2][0:7] == .rows[3][0:7] and .rows[2][8] == 0 and .rows[3][8] == 1' "$tmp/rows" >/dev/null

# A changed result and a failed contract must each defeat replay.
sed 's/(xs.len() as i64)/0i64/' "$tmp/slice.mkt" > "$src"
compile "$tmp/changed.core"
reject --check slice i16 "$tmp/changed.core" "$tmp/inputs"
sed '/^fn features/s/ {$/ ensures result[0] == 0 {/' "$tmp/slice.mkt" > "$src"
compile "$tmp/contract.core"
reject --check slice i16 "$tmp/contract.core" "$tmp/inputs"
printf '%s\n' '[[],[]]' > "$tmp/empty"
reject --check slice u16 "$tmp/slice-i16.core" "$tmp/empty"
reject --check vector i16 "$tmp/slice-i16.core" "$tmp/empty"
reject --check graph bool "$tmp/inputs"
reject --source slice i64
reject --source graph u32 ignored
reject --rows unknown i8
printf '%s\n' '[[1],[2],[256]]' > "$tmp/bad"
reject --rows slice u8 "$tmp/bad"
echo 'Checked all columns on 96 generated sequences, 96 generated graphs and both learn-shapes tables.'
