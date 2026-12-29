#!/bin/sh
# Portable, reduced input. The fixture exercises the interpreters and
# equation generator. Only check.sh runs the actual Mach-O reader.
set -eu
export LC_ALL=C
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/test-compression.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' INT HUP TERM
case $# in
    0) cp -R "$here/Kamotsu.toml" "$here/src" "$tmp/"
       "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
       tool=$tmp/target/debug/compression ;;
    1) case "$1" in /*) tool=$1 ;; *) tool=$PWD/$1 ;; esac ;;
    *) echo 'usage: test.sh [CHECKER]' >&2; exit 2 ;;
esac
cd "$tmp"
gzip -dc "$here/fixture/image.gz" > image
gzip -dc "$here/fixture/core.gz" > core
cp "$here/fixture/index.json" index
cp "$here/fixture/ranges.json" ranges
"$tool" image core index ranges > packet
head -n1 packet > report
cmp "$here/fixture/report.json" report
{
    cat "$here/Prelude.lean.inc" "$here/../core_axioms.lean.inc"
    printf '\n'
    tail -n +2 packet
} > Compression.lean
echo '97a07620304424f86eb139eeaf14e781605e1067f8c771155354f7b42dfacfa6  Compression.lean' | shasum -a 256 -c -
reject() {
    reason=$1
    shift
    status=0
    "$tool" "$@" >partial 2>errors || status=$?
    if [ "$status" != 1 ] || [ -s partial ] || ! grep -Fq "$reason" errors; then
        echo "failed refusal for $* ($reason)" >&2
        cat errors >&2
        exit 1
    fi
}
# Change the count of the two known rotate instructions.
cp image edit
printf '\031' | dd of=edit bs=1 seek=1773 conv=notrunc 2>/dev/null
reject 'counterexample to SHA compression' edit core index ranges
cp image edit
printf '\015' | dd of=edit bs=1 seek=7341 conv=notrunc 2>/dev/null
reject 'counterexample to SHA compression' edit core index ranges
cp image edit
printf '\000\000\000\000' | dd of=edit bs=1 seek=1576 conv=notrunc 2>/dev/null
reject 'unsupported compression word' edit core index ranges
jq -c '.fns[7].params[0].mode="Ref"' core > edit
reject 'unexpected ABI' image edit index ranges
jq -c '.fns[23].name.name="changed"' core > edit
reject 'unmodeled call' image edit index ranges
jq -c '.fns[24].effects=["io"]' core > edit
reject 'unexpected ABI' image edit index ranges
jq -c '.[0:1]' ranges > edit
reject 'missing compression entry' image core index edit
jq -c '.[1]=.[0]' ranges > edit
reject 'invalid compression' image core index edit
jq -c '.[1][3]+=4' ranges > edit
reject 'unaccounted compression machine word' image core index edit
jq -c '.[0][2]+=4' ranges > edit
reject 'invalid compression' image core index edit
jq -c '.segments[0][6]=7' index > edit
reject 'invalid compression' image core edit ranges
jq -c '.segments[0][4]=40000' index > edit
reject 'invalid compression' image core edit ranges
echo 'Checked 260 checkpoints, nine Lean equations and 12 refusals.'
