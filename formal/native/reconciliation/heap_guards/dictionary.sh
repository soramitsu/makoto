#!/bin/sh
# The two children encode different observations. Exchange the serialized
# references after compression and require the independent expansion to fail.
set -eu
bin=$1
cd "$2"
for tag in 4 2 0 2 4 3 3 1 2 4; do
    printf '%b' "\\0$tag"
    dd if=/dev/zero bs=71 count=1 2>/dev/null
done >examples
: >nocuts
"$bin" compress examples nocuts >dictionary
test "$(wc -c <dictionary)" -eq 256
test "$("$bin" expand examples dictionary)" = '0 1 2 5 6 7 8 9'
cp dictionary reversed
dd if=dictionary of=reversed bs=8 skip=31 seek=30 count=1 conv=notrunc 2>/dev/null
dd if=dictionary of=reversed bs=8 skip=30 seek=31 count=1 conv=notrunc 2>/dev/null
rc=0
"$bin" expand examples reversed >expanded 2>reason || rc=$?
test "$rc" = 1
test ! -s expanded
test "$(cat reason)" = 'lossy guard dictionary'
echo 'Expanded the original guard sequence and detected swapped children.'
