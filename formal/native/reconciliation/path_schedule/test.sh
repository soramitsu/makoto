#!/bin/sh
# Pinned against the independent depth-first evaluator on a synthetic
# four-root graph. No instruction image or solver is needed here.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    bin="$dir/path_schedule"
    sh "$here/../../toolchain.sh" "$MAKOTO_DRIVER" "$here" "$bin"
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$dir"
digest() {
    if command -v sha256sum >/dev/null; then sha256sum "$1" | cut -c1-64
    else shasum -a 256 "$1" | cut -c1-64
    fi
}
reject() {
    rc=0
    "$bin" "$@" >actual 2>error || rc=$?
    test "$rc" = 1 && test ! -s actual || { echo "expected refusal for $*" >&2; exit 1; }
}
edges=$here/edges.json
receipts=$here/receipts.json
"$bin" plan "$edges" >actual
test "$(digest actual)" = 81cf249f48b284e995e7f770e41b124e9a9bc1321417e1acbd32ca1c11cc6b16
"$bin" report "$edges" "$receipts" >actual
test "$(digest actual)" = efe88ae6f232c344c24ab0829b4198fb7f7be050ca3d8f77d6599a8f3ac042ac

# Unaccounted cycle, bad alignment, bad bounds, too many successors,
# wrong path count, skipped instruction and fewer than 989 rows.
for row in '336,0' '336,5' '336,-4' '336,3956' '336,4,4' '4' '336,8'; do
    sed "s/^\[\[336,4\]/[[$row]/" "$edges" >bad
    reject plan bad
done
sed 's/^\[\[336,4\],/[/' "$edges" >bad
reject plan bad
reject unknown "$edges"
reject report "$edges"
for edit in 's/0-0-84/0-1-761/' 's/0-1-761/0-1-return/' 's/6a4d8c/6A4d8c/' 's/6a4d8c/64/'; do
    sed "$edit" "$receipts" >bad
    reject report "$edges" bad
done
printf '[]' >bad
reject report "$edges" bad
reject pairs bad
grep -Fxq 'missing selector term' error
awk 'BEGIN {
    printf "["
    for (i=255; i>=0; i--) printf "%s[%d,%d]", (i==255?"":","), i+1, i
    printf "]"
}' >pairs
awk 'BEGIN {
    printf "["
    for (i=255; i>=0; i--) printf "%s%d", (i==255?"":","), i
    printf "]"
}' >expected
"$bin" pairs pairs >actual
cmp expected actual
for row in '1,0' '257,256' '256,254' '255' '255,256,0' '256,256'; do
    sed "s/^\[\[256,255\]/[[$row]/" pairs >bad
    reject pairs bad
    grep -Fxq 'unexpected or duplicate selector term' error
done
echo 'Matched the 60-path schedule, ordered receipts and all 256 reversed selector terms.'
