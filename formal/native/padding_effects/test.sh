#!/bin/sh
# The reduced fixture preserves the four preconditions, complete helper
# bodies, linked instruction ranges and import addresses of the reference.
set -eu
export LC_ALL=C
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/test-padding.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' INT HUP TERM
case $# in
    0) cp -R "$here/Kamotsu.toml" "$here/src" "$tmp/"
       "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
       tool=$tmp/target/debug/padding_effects ;;
    1) case "$1" in /*) tool=$1 ;; *) tool=$PWD/$1 ;; esac ;;
    *) echo 'usage: test.sh [CHECKER]' >&2; exit 2 ;;
esac
cd "$tmp"
gzip -dc "$here/fixture/core.json.gz" >core
gzip -dc "$here/fixture/words.gz" >words
cp "$here/fixture/ranges.json" ranges
cp "$here/fixture/linkage.json" imports
"$tool" compare words core ranges imports >packet
head -n 1 packet >report
cmp "$here/fixture/report.json" report
tail -n +2 packet >ShaPadding.lean
"$tool" observe words core ranges imports >observed
shasum -a 256 -c - <<'EXPECTED'
556dbaca0f8375fa5f404de19df533793bff796b02b5d3fd8c8950bc703b838d  observed
6e33bcdd4a11d04d10d825dff8e6d53809a57dd851dfdf3da09000d650878915  ShaPadding.lean
EXPECTED
for f in 0 1 2 3; do
    jq ".fns[$f]" core >function.json
    test "$("$tool" shape function.json)" = "$((64+64*(f/2)))"
done

refuse() {
    status=0
    "$tool" "$@" >partial 2>error || status=$?
    if [ "$status" != 1 ] || [ -s partial ] || [ ! -s error ]; then
        echo "failed refusal: $*" >&2
        exit 1
    fi
}
# Same edits as the full Saniwa controls, relocated into the compact
# image. The portable observer must retain each changed instruction.
edit() {
    cp words altered
    printf '%b' "$2" | dd of=altered bs=1 seek="$1" conv=notrunc 2>/dev/null
    refuse compare altered core ranges imports
    "$tool" observe altered core ranges imports >modified
    if cmp -s observed modified; then exit 1; fi
    jq -cS '[.rows[].effects]' modified >actual
    cmp expected actual
}
jq -cS '[.rows[].effects]' observed >expected
edit 49 '\0374\0100\0323'
edit 53 '\0030'
edit 122 '\0120'
edit 116 '\0001'
edit 1 '\0370'
edit 80 '\0350\0017'
edit 32 '\0133'
edit 236 '\0040\0000'

for change in '.fns[0].ret="Bool"' '.fns[1].params[0].mode="Ref"' \
    '.fns[2].locals[0].ty.Array[1]=129' '.fns[0].body[2].kind.Return.value={}' \
    '.fns[0].body[1].kind.While.body[0].kind.BoundsCheck.place.local=1' \
    '.fns[0].body[1].kind.While.body[1].kind.Assign.src.Const.Int.value="1"' \
    '.fns[3].body[1].kind.While.body[3].kind.Let.rv.Binary.rhs.Const.Int.value="9"' \
    '.fns[3].body[1].kind.While.body[5].kind.Let.rv.Cast.wrapping=false'; do
    jq -c "$change" core >bad
    refuse compare words bad ranges imports
    refuse observe words bad ranges imports
done
for change in 'del(.[0])' '.[0]=.[1]' '.[2][2]=500' '.[1][3]=17'; do
    jq "$change" ranges >bad
    refuse compare words core bad imports
done
jq '.imports+=.imports' imports >bad
refuse compare words core ranges bad
refuse compare words core ranges imports extra
echo 'Compared all 194 suffix starts, both length writers and 60 instructions. Rejected 22 changed inputs.'
