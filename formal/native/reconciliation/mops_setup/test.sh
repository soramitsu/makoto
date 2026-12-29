#!/bin/sh
# Check both halves of a SET handler and the full four-operation Lean output.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
trap 'exit 1' HUP INT TERM
if test "$#" = 0; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$dir/"
    "${KAMOTSU:-kamotsu}" --package "$dir" build >&2
    bin="$dir/target/debug/mops_setup"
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
cp "$here/fixtures/"* .
"$bin" source set set.sail.in >source
test "$(digest source)" = dbee7d19242102484622583b26a75190c5cf5342d1c96bee7745b1a81b3be5bc
"$bin" extract set set.c.in >prologue
test "$(digest prologue)" = b8595caf497a65b8831fe98969eda1991e2dce902286380641432d076c6bff01
jq -e --slurpfile rows effects.json 'del(.code)==$rows[0][2]' prologue >/dev/null
"$bin" evaluate set set.c.in >main
test "$(digest main)" = 33d8eb9e78691962fda7b36a88feca640a7c736e9d3b6e8a2187e4f20fbb303d
jq -e --slurpfile rows resume.json 'del(.code)==$rows[0][2]' main >/dev/null
for edit in 's/supports_option_a/supports_option_b/' 's/0b0010/0b1110/' \
            's/setsize - postsize/postsize - setsize/' 's/wrong_option : bool = true/wrong_option : bool = false/'; do
    sed "$edit" set.sail.in >bad
    reject source set bad
done
for edit in 's/INT64_C(63)/INT64_C(61)/' 's/updated, INT64_C(0)/updated, INT64_C(1)/' \
            's/0xFFFFFFFFFFFFFFFF/0xFFFFFF/' 's/znzzcv/zunknown/'; do
    sed "$edit" set.c.in >bad
    reject extract set bad
done
for edit in 's/zd, zs, zn/zs, zd, zn/' 's/sail_assert(zero/sail_assert(disabled/' \
            's/end_block_exception_4/end_block_exception_/' 's/UINT64_C(64)/UINT64_C(56)/' \
            's/bits, zsetsizze/bits, ztoaddress/' 's/INT64_C(1)/INT64_C(2)/'; do
    sed "$edit" set.c.in >bad
    reject evaluate set bad
done
setup=$here/IntegratedMemoryExtracted.lean.in
gate=$here/IntegratedMemoryGate.lean.in
"$bin" setup-lean effects.json "$setup" >extracted
test "$(digest extracted)" = aed0604c9d9c69f3d7be4780b2ef7daaab63fe65db2bfe3218aa888819dad161
"$bin" gate-lean resume.json "$gate" >checked
test "$(digest checked)" = b330dbc8bdb9296b2fe042dc0f6d674013100e1f4e4d1bc425785555fd5acad1
# A different immediate is a well-formed C input. Carry it into the
# generated equation so an independent Lean proof can catch the change.
sed 's/0b0010/0b0110/' set.c.in >other
"$bin" extract set other >row
jq -e '.result[3]=="(if a then 0 else 6)"' row >/dev/null
jq --slurpfile row row '.[2]=$row[0]' effects.json >changed
"$bin" setup-lean changed "$setup" >altered
grep -Fq '(if a then 0 else 6)' altered
for edit in '.[0].events[0][0][0]="false"' '.[2].stage="0"' '.[1].kind="cpy"'; do
    jq "$edit" resume.json >bad
    reject gate-lean bad "$gate"
done
jq '.[1].result |= .[1:]' effects.json >bad
reject setup-lean bad "$setup"
echo "Checked MOPS setup, continuation and both Lean modules"
