#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" -eq 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    bin=$work/target/debug/copy_loop
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$work"
cp "$here/function.json" fn
test "$("$bin" fn)" = ok
jq '.body[1].kind.While.body |= ([{kind:{Ghost:null}}] + .) |
    .requires[0].prop |= {kind:{View:.}}' fn > changed
test "$("$bin" changed)" = ok
refuse() {
    jq "$1" fn > changed
    rc=0
    "$bin" changed >out 2>err || rc=$?
    test "$rc" = 1
    test ! -s out
    grep -Fq "$2" err
}
refuse '.params[0].mode="Ref"' 'ABI'
refuse '.locals[9].ty.Int="U16"' 'ABI'
refuse 'del(.requires[0])' 'preconditions changed'
refuse '.requires[0].prop.kind.Binary[0]="Or"' 'preconditions changed'
refuse '.requires[0].prop.kind.Binary[2].kind.Binary[2].kind.Binary[0]="Add"' 'preconditions changed'
refuse '.requires[0].prop.kind.Tag=0' 'unexpected copy precondition'
refuse '.body[0].kind.Let.rv.Use.Const.Int.value="1"' 'entry or exit'
refuse '.body[2].kind.Ghost=null' 'entry or exit'
refuse '.body[1].kind.While.head[1].kind.Let.rv.Binary.op="Le"' 'loop condition'
refuse '.body[1].kind.While.cond.Copy=4' 'loop condition'
refuse '.body[1].kind.While.body[4].kind.Assign.place.proj[0].Index=8' 'Core byte access'
refuse '.body[1].kind.While.body[6].kind.Let.rv.Binary.rhs.Const.Int.value="2"' 'Core byte access'
for i in 0 1 2 3 4 5 6 7; do
    refuse "del(.body[1].kind.While.body[$i])" 'Core byte access'
done
echo "Checked the Core copy loop and 20 refusals."
