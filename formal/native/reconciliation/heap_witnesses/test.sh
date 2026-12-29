#!/bin/sh
# Snapshot identities, packed row witnesses and Lean counterexamples.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$dir/"
    "${KAMOTSU:-kamotsu}" --package "$dir" build >&2
    bin=$dir/target/debug/heap_witnesses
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

digest() {
    if command -v sha256sum >/dev/null; then sha256sum "$1" | cut -c1-64
    else shasum -a 256 "$1" | cut -c1-64
    fi
}

"$bin" examples >cases.bin
"$bin" malformed >damaged.bin
test "$(digest cases.bin)" = 2132a4c600562ecb1b83daa130acb84fad622858120d5670b192be556c6caf68
test "$(digest damaged.bin)" = 1abe36321fa0a64b2f03d3124cf2271bc9b294237347cb953cb80f9d2f91e0c0
test "$("$bin" counts)" = '[null,false,1,20069981,"33",33.0]'

# One length prefix, then three stamps with 1394, 1394 and 1393
# nine-word rows and a two-word footer.
dd if=cases.bin of=timeline bs=8 skip=1 count=$((301096/8)) 2>/dev/null
dd if=cases.bin of=first bs=8 skip=3 count=$((1394*9)) 2>/dev/null
dd if=cases.bin of=second bs=8 skip=$((5+1394*9)) count=$((1394*9)) 2>/dev/null
gzip -dc "$fixtures/prior.gz" >prior
: >empty
"$bin" pack first empty >earlier
"$bin" pack second prior >later
test "$(digest earlier)" = 657e1b063e944954c9c2193d97caab349c80ab0cb8aeb382e0226f6b3aaebcea
test "$(digest later)" = 0edc2c16b2efeb16b96d49aa54b4940d387d5825f4e60f1ab11c3fa1e91ce9b0
"$bin" kernel earlier later >Probe.lean
test "$(digest Probe.lean)" = b3232ea2ba7ef55cdc11e0fde5c0afe9e2e6079af154ebd7e83c1b37ea629816
cat prior prior >bad
reject '' pack first bad
printf '!' >bad
reject '' pack bad empty
reject '' pack first bad
for column in 0 72 74 76 78 80; do
    cp later bad
    printf '\377\377' | dd of=bad bs=1 seek=$((1393*82+column)) conv=notrunc 2>/dev/null
    reject 'different packed heap witnesses' kernel earlier bad
done

gzip -dc "$fixtures/timeline.lean.gz" >HeapObserved.lean
"$bin" timeline "$fixtures/timeline.json" timeline HeapObserved.lean
reject 'different snapshot or source digest' timeline "$fixtures/timeline.json" empty HeapObserved.lean
sed 's/"new_ids":1/"new_ids":2/' "$fixtures/timeline.json" >bad
reject 'different timeline coverage' timeline bad timeline HeapObserved.lean
sed 's/"old_size":8/"old_size":9/' "$fixtures/timeline.json" >bad
reject 'different resize witness' timeline bad timeline HeapObserved.lean

if test -n "${MAKOTO_TEST_HEAP_LEAN:-}" && test -n "${MAKOTO_TEST_LEAN_BIN:-}"; then
    LEAN_PATH="$MAKOTO_TEST_HEAP_LEAN" "$MAKOTO_TEST_LEAN_BIN/lean" -j1 -DwarningAsError=true Probe.lean
fi

# Compare the native producer against the original independent inputs
# before checking the command-line controls and their error paths.
mkdir saved
"$bin" prepare timeline 33 saved . plain >actual.json
printf '\n' >>actual.json
cmp "$fixtures/timeline.json" actual.json
cmp HeapObserved.lean saved/HeapObserved.lean
"$bin" probe >actual.lean
cmp Probe.lean actual.lean
printf 'A' >one
"$bin" expression 1 one >expr
test "$(cat expr)" = '(0x41 >>> (8*(i-0)))'
reject '' expression 2 one
reject '' expression 0 one
"$bin" records 33 timeline >ranges
test "$(wc -c <ranges)" -eq 72
reject 'invalid heap footer' records 34 timeline
HEAP_WITNESSES=$bin sh "$here/../heap_certificate.sh" --controls
