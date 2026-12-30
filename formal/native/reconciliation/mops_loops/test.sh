#!/bin/sh
# Check the eight outer loops, both tag loops and the ten Lean arms.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
trap 'exit 1' HUP INT TERM
if test "$#" = 0; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$dir/"
    "${KAMOTSU:-kamotsu}" --package "$dir" build >&2
    bin="$dir/target/debug/mops_loops"
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$dir"
reject() {
    rc=0
    "$bin" "$@" >out 2>err || rc=$?
    test "$rc" = 1 && test ! -s out && test -s err || exit 1
}
digest() {
    shasum -a 256 "$1" | cut -c1-64
}
cp "$here/fixtures/"*.json .
i=0
for kind in cpy cpyf set setg; do
    "$bin" rows "$i" "$kind.json" >"rows$i"
    "$bin" controls "$i" "$kind.json" >"edits$i"
    # Change operands, NZCV writeback and both exit conditions independently.
    for edit in '.[0][3][1]=32' '.[-1][2][-1][1]="zPSTATE.zC"' \
                '.[-2][2][1][1][2]=1' '.[-2][3][1][1][2]=1'; do
        jq -c "$edit" "$kind.json" >bad
        reject rows "$i" bad
    done
    i=$((i+1))
done
jq -cs 'add' rows0 rows1 rows2 rows3 >steps
jq -cs 'add' edits0 edits1 edits2 edits3 >edits
test "$(digest steps)" = 96c4e5afc683b43aba93ca83ef8e7057f679c690b7461ce1a3308fc4ebd546b7
test "$(digest edits)" = 05eb39aba2ce195021f108e7a6f69780e874d6e04ee8a447338a6838ab689acd
jq -e 'length==56 and ([.[][2]]|unique|length)==9' edits >/dev/null
template=$here/IntegratedRows.lean.in
"$bin" lean steps "$template" >result
test "$(digest result)" = 4a3cc59896c34e3f807879d70e77cfa7094c7814d7ead6c943fda063f7a10a5b
# Reverse the table. Arm names depend on the input order.
jq -c reverse steps >reversed
"$bin" lean reversed "$template" >result
test "$(digest result)" = cbcb3b4ad99787e28d699f6a5d0e8fa904573c28aa7e4d1bafcc5f739d141745
# Well-formed arithmetic changes must reach the independent proof.
jq -c '.[-2][2][0][7][0][2][0]="-"' set.json >changed
"$bin" rows 2 changed >changedRows
jq -cs 'add' rows0 rows1 changedRows rows3 >newSteps
"$bin" lean newSteps "$template" >result
test "$(digest result)" = 645cfba649c6b8c083c0503b5d9c3e9f090566148063ca3ec7da2408b64363d1
for edit in '.[1]=.[0]' '.[1].guard[2]=1' '.[0].after.d=["*","b","d"]' \
            '.[3].stores[0][0]=2' '.[9].width=1'; do
    jq -c "$edit" steps >bad
    reject lean bad "$template"
done
reject controls 4 setg.json
reject rows 0 set.json
echo "Checked ten MOPS arms, 56 mutations and the generated Lean equations"
