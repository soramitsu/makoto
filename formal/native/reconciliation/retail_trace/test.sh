#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" -eq 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    bin=$work/target/debug/retail_trace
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

# The seed-independent fixture has the same 33 segments and 3,137
# scalar payments as the full schedule. Both digests are from independent
# reference routines, including the metadata line before the Lean source.
export LC_ALL=C
printf '\023\041\057\076\115\135\155\174\213\233\253\273\313\333\353\373' >calls
dd if=/dev/zero of=image bs=1 count=0 seek=537352 2>/dev/null
dd if=/dev/zero of=kinds bs=1 count=0 seek=1000000 2>/dev/null
i=0
while [ "$i" -lt 13 ]; do
    n=255
    if [ "$i" = 12 ]; then n=77; fi
    dd if=/dev/zero bs=1 count=$n 2>/dev/null | tr '\000' '\001' |
        dd of=kinds bs=1 seek=$((65535*i+65280)) conv=notrunc 2>/dev/null
    i=$((i+1))
done
set --
i=0
while [ "$i" -lt 33 ]; do
    "$bin" sample "$i" calls kinds >"pc$i"
    set -- "$@" "pc$i"
    i=$((i+1))
done
test "$(cat "$@" | shasum -a 256 | cut -d' ' -f1)" = 88dbd4461dbe9b3b05f675ec606bf39a26f4b2c1e51577c3039777bf475c1e85
"$bin" source image calls "$@" >out
test "$(shasum -a 256 out | cut -d' ' -f1)" = 7499cd3fa68816e0ccab6277ef55cca9ab81645a1ea80f62b8851bd7b5a02c1a
# The final page can contain every reached instruction and still be short.
head -c $((0x47000-1)) image >short
refuse source short calls "$@"
grep -q 'incomplete code page' log
cp pc1 first
: >pc1
refuse source image calls "$@"
grep -q 'missing scalar PC' log
mv first pc1
printf '\000\000\000\000' | dd of=pc1 bs=1 seek=$((4*(67+5121*255+140+13))) conv=notrunc 2>/dev/null
refuse source image calls "$@"
grep -q 'unexpected scalar PC' log
"$bin" sample 1 calls kinds >pc1
printf '\000' >>pc32
refuse source image calls "$@"
grep -q 'PC expansion mismatch at segment 32' log
printf '\000' | dd of=pc0 bs=1 count=1 conv=notrunc 2>/dev/null
refuse source image calls "$@"
grep -q 'PC expansion mismatch at segment 0' log

# The final 255 (or 79) kinds of each batch come from the independent
# seed generator. They select the full production offset stream, while
# the linked bytes remain a separately pinned, data-only fixture.
gzip -dc "$here/../retail_schedule/fixtures/control.gz" >control
refuse report control calls "$@"
grep -q 'wrong retail image' log
i=0
while read -r line; do
    offset=$((65535*i+65280))
    if [ "$i" = 15 ]; then offset=$((65535*i+16896)); fi
    printf '%s' "$line" | xxd -r -p | dd of=kinds bs=1 seek="$offset" conv=notrunc 2>/dev/null
    i=$((i+1))
done <"$here/fixtures/suffixes.hex"
test "$i" = 16
i=0
while [ "$i" -lt 33 ]; do
    "$bin" sample "$i" calls kinds >"pc$i"
    i=$((i+1))
done
"$bin" fixture-report control calls "$@" >bundle
head -n 1 bundle | jq -jcS . >report
test "$(shasum -a 256 report | cut -d' ' -f1)" = be9f70223b000118385d8a674b2ccb74e4737f82a133af3a07b8b0bfaae2ba35
test "$(tail -n +2 bundle | shasum -a 256 | cut -d' ' -f1)" = 2ba4acc462d49cd28ab91e266fb4ebab7c5fa88bd387604a649198e7c98a9fa4
# An internally consistent alternative expansion must still fail the
# independent trace digest, even when every offset reconstructs.
dd if=/dev/zero of=kinds bs=1 seek=65280 count=255 conv=notrunc 2>/dev/null
"$bin" sample 1 calls kinds >pc1
refuse fixture-report control calls "$@"
grep -q 'wrong retail trace' log
echo 'Matched 33 retail segments, 971 PCs, twelve ranges, five pages and the complete trace report.'
