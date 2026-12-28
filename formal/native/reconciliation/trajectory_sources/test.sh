#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" -eq 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    bin=$work/target/debug/trajectory_sources
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$work"
refuse() {
    rc=0
    "$bin" "$@" > partial 2> log || rc=$?
    test "$rc" = 1
    test ! -s partial
    test -s log
}
# 1,000,000 rows, maximum-width words, 3,137 payments in the tails
# of the first 13 calls. The original proposal generator emitted
# 123 intervals, 16 sections, 17 bridges and the final theorem.
export LC_ALL=C
dd if=/dev/zero of=boot bs=1 count=0 seek=50542768 2>/dev/null
dd if=/dev/zero bs=1000000 count=32 2>/dev/null | tr '\000' '\377' |
    dd of=boot bs=$((542768+1000000)) seek=1 conv=notrunc 2>/dev/null
i=0
while [ "$i" -lt 13 ]; do
    n=255
    if [ "$i" = 12 ]; then n=77; fi
    dd if=/dev/zero bs=1 count=$n 2>/dev/null | tr '\000' '\001' |
        dd of=boot bs=1 seek=$((542768+65535*i+65280)) conv=notrunc 2>/dev/null
    i=$((i+1))
done
set -- "$here/Section.lean.in" "$here/Call.lean.in" "$here/Closed.lean.in"
"$bin" joins boot "$@" > modules
test "$(shasum -a 256 modules | cut -d' ' -f1)" = 8679f050c0ded250d89f244ac9b15e3b6dbfa59faa5bfead853af341e6083d33
refuse joins boot "$2" "$1" "$3"
refuse joins modules "$@"
printf '\000' | dd of=boot bs=1 seek=608048 conv=notrunc 2>/dev/null
refuse joins boot "$@"
grep -q 'incomplete vector schedule' log
echo 'Matched 157 Lean modules for a million rows and refused a changed payment count.'
