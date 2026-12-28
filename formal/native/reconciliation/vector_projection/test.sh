#!/bin/sh
set -eu

here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
temp=$(mktemp -d)
trap 'rm -rf "$temp"' EXIT
if [ "$#" = 0 ]; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$temp/"
    "${KAMOTSU:-kamotsu}" --package "$temp" build >&2
    bin=$temp/target/debug/vector_projection
else
    bin=$1
fi
cd "$temp"
reject() {
    if "$bin" "$@" >out 2>err || [ -s out ]; then
        echo "Unexpected acceptance of $*" >&2
        exit 1
    fi
    grep -q 'invalid vector projection' err
}
matches() {
    test "$(shasum -a 256 "$1" | cut -d' ' -f1)" = "$2"
}
# The original terms and bounds readers produced the reference digest.
# The two traces are independent inputs, including their event lists.
jq -c '
    def leaf($x): ["done",[[],["Z_read",["arg",1],["arg",0]],["DIV",["arg",0],["arg",2]],
        ["Elem_set",["previous"],["lane"],["arg",2],$x],["arg",1],["arg",0]]];
    . as $case |
    [(.expressions[] | leaf(.)),.trees[]] |
    map([$case.parameters,$case.domain,.,.,$case.conversions])
' "$here/cases.json" > rows
ops=$here/operations.json
"$bin" rows "$ops" > result
matches result 10cde0e6038a18e7a55b67132b222cee3961de3ad063fce72a17537cabadc31e
test "$(jq 'length' result)" = 63
test "$(jq '[.[][2][0]]|add' result)" = 882
test "$(jq '[.[][3]]|add' result)" = 56730
# Keep a valid first item so failures also test suppression of partial outputs.
jq -c '
    . as $c | (.invalid[] | [$c.parameters,$c.domain,.,.,$c.conversions]),
    (.unsafe[] | [$c.parameters,$c.domain,$c.trees[0],$c.trees[0],[.]])
' "$here/cases.json" > negative
test "$(wc -l < negative | tr -d ' ')" = 19
while IFS= read -r record; do
    jq -c --argjson invalid "$record" '[.[0],$invalid]' rows > bad
    reject bad "$ops"
done < negative
for edit in '.[1][1].VL[2]=513' '.[1][1].d[1]=32' '.[1][1].g[1]=16' '.[1][1].esize=[7]' \
    '.[1][0][0]=["v"]' '.[1][0]+=[["da"]]' '.[1][3][1][0]=[1]' '.[1][3][1][3][4]=8'; do
    jq -c "$edit" rows > bad
    reject bad "$ops"
done
echo "Matched 63 vector projections, 882 conversion checks and 56,730 placements"
