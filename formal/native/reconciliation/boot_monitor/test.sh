#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" -eq 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    bin=$work/target/debug/boot_monitor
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

matches() {
    test "$(shasum -a 256 "$1" | cut -d' ' -f1)" = "$2"
}
matches "$here/../vector_continuous.h" 69c30023f42df30ea2dc4464d68ebbaa06281aef2200915b40776f07cf031dae
matches "$here/../vector_sail.c" c50ff8af5cc1263b7157d8cb05e4157419c914093966e54917d9c92a59619ba8
matches "$here/../vector_trace.h" d62369f2f4740f281a79bece878ebcb6db4e9b9aa2b2ecc2bab92492f5d07ba3

# All six identities are from the original independent generator and tests.
"$bin" header >raw
mv raw header
"$bin" packet >raw
mv raw packet
matches header 0b5a7490c20ab53ea12ddb5254b6ead1efcf281d435f9b5a3f68143d67526731
matches packet 56ab7de99043764f841d80464549d75f20c83759229f548b0a3b12745cf025e0
"$bin" module header packet >original
matches original eccb3b107dc04e7357993094ee9f686ec5dce5227395c65d8f838e024990aebf
for name in geometry entries layout; do "$bin" "$name" >raw; mv raw "$name"; done
matches geometry 8e7cd3417a7b6e299ee58e2e65ae3da2c8ecfc48d638c0f2e530fc391d6d7fd1
matches entries 4c4608e2f49edb4f4b12ab21c5f610d68f99c280f15f4c828ca40f85833214ee
matches layout 032b1aeed032158d8e30a2be7cbd197db1bf1959b256abddc62f7c86ec3b660b
head -c 1023 header >bad
refuse module bad packet
grep -q 'wrong boot header size' log
cat header >bad
printf X >>bad
refuse module bad packet
head -c 711 packet >bad
refuse module header bad
grep -q 'wrong control file size' log
cat packet >bad
printf X >>bad
refuse module header bad
i=0
while [ "$i" -lt 89 ]; do
    cp packet bad
    printf '\125' | dd of=bad bs=1 seek=$((8*i)) conv=notrunc 2>/dev/null
    refuse module header bad
    grep -q '^wrong control observation ' log
    i=$((i+1))
done
echo 'Matched the boot projection and its three mutations. Rejected all 89 changed counters.'

# Only use dependencies from a local build. A negative case must first
# elaborate its own RetailBoot, then fail at the intended theorem.
if [ -z "${MAKOTO_TEST_RETAIL_LEAN:-}" ] || [ -z "${MAKOTO_TEST_LEAN_BIN:-}" ]; then
    echo 'Skipped theorem checks. Set MAKOTO_TEST_RETAIL_LEAN and MAKOTO_TEST_LEAN_BIN to run them.'
    exit 0
fi
for name in original geometry entries layout; do
    mkdir "$name-test"
    cp "$name" "$name-test/RetailBoot.lean"
    cp "$here/../RetailMonitor.lean" "$name-test/"
    (
        cd "$name-test"
        export LEAN_PATH="$PWD:$MAKOTO_TEST_RETAIL_LEAN"
        lean="$MAKOTO_TEST_LEAN_BIN/lean"
        "$lean" -j1 -s65536 -o RetailBoot.olean RetailBoot.lean
        rc=0
        "$lean" -j1 -s65536 RetailMonitor.lean >result 2>&1 || rc=$?
        if [ "$name" = original ]; then
            test "$rc" = 0
            if grep -q sorryAx result; then exit 1; fi
        else
            test "$rc" = 1
            grep -q 'error:' result
            grep -q "'NiuePay\.RetailMonitor\.$name' .*sorryAx" result
        fi
    )
done
echo 'Checked layout, geometry and descriptor theorems against changed observations.'
