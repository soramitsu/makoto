#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    bin=$tmp/target/debug/scratch_layout
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$tmp"
source_file=$here/unit.c
check() {
    "$bin" "$1" "$here/functions.json" >output
    jq -Sc . output >sorted
    cmp "$here/layout.json" sorted
}
refuse() {
    rc=0
    "$bin" changed "$here/functions.json" >output 2>errors || rc=$?
    test "$rc" = 1
    test ! -s output
    grep -Fq "$1" errors
}
edit() {
    sed "$1" "$source_file" >changed
    refuse "$2"
}
# The unit is data. No host C tools are involved.
check "$source_file"
cp "$source_file" changed
printf 'zghz10_more _zghz10 zghz100 zghz11s\n' >>changed
check changed
printf 'zghz12\n' >>changed
refuse 'nonlocal use'
edit 's/zalpha(uint64_t n)/zalpha(uint64_t k)/' 'wrong C body'
edit 's/zalpha(uint64_t);/zdelta(uint64_t);/' 'missing generated prototype'
edit 's/lbits zghz11/lbits zghz10/' 'repeated static cell'
edit 's/^lbits zghz11/ bits zghz11/' 'noncontiguous scratch declarations'
edit 's/CREATE(sail_int)/CREATE(sail_inx)/' 'different startup'
edit 's/KILL(lbits)/KILL(mbits)/' 'different finish'
edit 's/zghz20/zghz10/g' 'shared temporary'
edit '/^void finish_zbeta/i\
zghz77
' 'foreign or undeclared scratch reference'
edit 's/^  startup_zalpha();/  startup_zbeta();/' 'missing or repeated model lifetime hook'
edit 's/^  finish_zalpha();/  finish_zbeta();/' 'missing or repeated model lifetime hook'
edit 's/^  finish_zbeta();/   finish_zbeta();/' 'unrecognized model lifetime call'
edit 's/^  startup_zbeta();/  startup_zbeta(); return;/' 'unrecognized model lifetime call'
edit '/^  startup_zalpha();$/i\
  if (ok)
' 'conditional initialization or shutdown'
edit '/^  finish_zalpha();$/i\
  return;
' 'conditional initialization or shutdown'
echo 'Matched the original scratch layout and rejected 15 altered translation units.'
