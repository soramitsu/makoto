#!/bin/sh
# Exercise guard dictionary round trips and lifetime checks.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$dir/"
    "${KAMOTSU:-kamotsu}" --package "$dir" build >&2
    bin=$dir/target/debug/heap_guards
else
    bin=$(CDPATH="" cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
fixtures=$here/fixtures
cd "$dir"
reject() {
    reason=$1
    shift
    rc=0
    "$bin" "$@" >out 2>err || rc=$?
    test "$rc" = 1
    test ! -s out
    test "$(cat err)" = "$reason"
}

# Small values as little-endian words. The only large fixture word
# is an address whose end wraps when the size is added.
words() {
    for n in "$@"; do
        if test "$n" = wrap; then
            printf '\370\377\377\377\377\377\377\377'
        else
            printf '%b' "$(printf '\\0%03o\\0%03o\\0%03o' "$((n%256))" "$((n/256%256))" "$((n/65536))")"
            printf '\0\0\0\0\0'
        fi
    done
}
words 1410 2 16 14 3 0 0 >counters
cp counters pin
printf eacf2ad6dc5589606518a6da5761aae399e6c68b02372168b761922603773ce8 >>pin
cp counters table
words 1400 8 8 1 >>table
reject 'different allocation counters' table table pin
last() {
    cp table candidate
    words "$@" >>candidate
}
last 1410 16 16 0
test "$("$bin" table candidate pin)" = verified
last 1410 16 16 1
reject 'different allocation inventory' table candidate pin
for row in "1400 8 8 1" "1411 16 16 0" "1410 wrap 16 0" "1410 0 16 0" "1410 16 0 0" "1410 16 16 2"; do
    last $row
    reject 'invalid initial or final block' table candidate pin
done

# Keep all allocator events, both identical initializations, and the
# first and last occurrence of every guard. The root has two leaves.
for tag in 4 2 0 2 4 3 3 1 2 4; do words "$tag" 0 0 0 0 0 0 0 0; done >events
: >empty
"$bin" compress events empty >wire
words 8 0 0 1 0 2 3 5 0 6 0 7 0 8 0 9 0 1 1 6 0 0 1 0 7 0 0 2 1 6 0 1 >expected
cmp wire expected
reject '' compress empty empty
words 0 4 11 0 0 >cuts
reject '' compress events cuts
printf '\0\1\2\5\6\7\10\11' >anchors
printf '\4\2\0\2\4\3\3\1\2\4' >normal
printf '\4\2\0\4\2\3\3\1\2\4' >swapped
"$bin" roundtrip anchors normal swapped
reject 'unexpected dictionary expansion' roundtrip anchors normal normal

# Only the fields needed to choose the edits are populated here.
dd if=/dev/zero of=single bs=72 count=3890 2>/dev/null
words 75502 120 | dd of=single bs=1 seek=$((53*72+8)) conv=notrunc 2>/dev/null
words 75511 192 8 1 | dd of=single bs=1 seek=$((154*72+8)) conv=notrunc 2>/dev/null
words 248 | dd of=single bs=1 seek=$((158*72+64)) conv=notrunc 2>/dev/null
"$bin" single-plan single >plan
cmp "$fixtures/single.edits" plan
printf 'trace := <2810,3890,75501,...>' >projection
"$bin" single-check "$fixtures/single.report" projection
reject 'wrong heap projection' single-check "$fixtures/single.report" empty

dd if=/dev/zero of=prefix bs=1 count=0 seek=$((442036*72)) 2>/dev/null
reject '' prefix-plan prefix
{ words 0; printf '\0\0\0\0\1\0\0\0'; } | dd of=prefix bs=1 seek=72 conv=notrunc 2>/dev/null
{ words 4; printf '\0\0\0\0\1\0\0\0'; } | dd of=prefix bs=1 seek=144 conv=notrunc 2>/dev/null
{ words 4; printf '\1\0\0\0\1\0\0\0'; } | dd of=prefix bs=1 seek=360 conv=notrunc 2>/dev/null
"$bin" prefix-plan prefix >plan
cmp "$fixtures/prefix.edits" plan
"$bin" prefix-check "$fixtures/prefix.report" empty

for profile in single prefix; do
    report=$fixtures/$profile.report
    sed '1s/^/0/' "$report" >bad
    reject 'different heap coverage' "$profile-check" bad projection
    i=2
    while test "$i" -le "$(wc -l <"$report")"; do
        sed "${i}s/.*/accepted/" "$report" >bad
        reject 'unexpected heap control verdict' "$profile-check" bad projection
        i=$((i+1))
    done
    cat "$report" "$report" >bad
    reject 'extra heap control verdict' "$profile-check" bad projection
done
