#!/bin/sh
# Check seed columns, waiver claims and measured PC verdicts.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$dir/"
    "${KAMOTSU:-kamotsu}" --package "$dir" build >&2
    bin=$dir/target/debug/seed_checks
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

"$bin" probes >probes
"$bin" waivers >waivers
test "$(digest probes)" = fbad6d29129ec906bb5fa4a630c9a75784cd5e07e4940bdbae0b1374ddc3debc
test "$(digest waivers)" = d06a4e30d8c58ea02fd971b65afefdaaa0c8e56da9a205bb3625bb92e7788382
"$bin" kernel "$fixtures/kernel.json"
sed 's/Quot.sound/other/' "$fixtures/kernel.json" >bad
reject 'wrong waiver proof or axioms' kernel bad
sed 's/is false/has a type error/' "$fixtures/kernel.json" >bad
reject 'expected false waiver proposition' kernel bad

i=0
while [ "$i" -lt 16 ]; do
    printf 'module%d\000' "$i"
    i=$((i+1))
done >modules
printf 'certificate' >>modules
"$bin" table "$fixtures/table.json" modules >names
grep -Fq '"RetailChunk00","RetailChunk01"' names
grep -Fq '"RetailChunk15"]' names
sed 's/81985529216486895/81985529216486894/' "$fixtures/table.json" >bad
reject 'broken cursor chain' table bad modules
printf '\000' >>modules
reject 'missing proof inputs' table "$fixtures/table.json" modules

# Supply a test pin for the small stand-in payload. The live checks hash
# the regenerated table and Lean modules against the original pins.
printf sample >payload
pin=af2bdbe1aa9b6ec1e2ade1d694f41fc71a831d0268e9891562113d8a62add1bf
"$bin" seed "$pin" "$fixtures/seed.json" payload
reject 'different seeded proof modules' seed "$pin" "$fixtures/seed.json" bad
sed 's/retail driver/retail count/' "$fixtures/seed.json" >bad
reject 'unexpected seed control verdict' seed "$pin" bad payload
sed 's/RetailChunk09/RetailChunk10/' "$fixtures/seed.json" >bad
reject 'different seeded endpoints or module order' seed "$pin" bad payload
sed 's/5349038068458057920/5349038068458057921/' "$fixtures/seed.json" >bad
reject 'different first draw' seed "$pin" bad payload
sed 's/"jobs":3/"jobs":1/' "$fixtures/seed.json" >bad
reject 'wrong archive arguments' seed "$pin" bad payload

dd if=/dev/zero of=zeros bs=255 count=1 2>/dev/null
reject 'missing scalar row choices' swap zeros
cp zeros kinds
printf '\001' | dd of=kinds bs=1 seek=23 conv=notrunc 2>/dev/null
"$bin" swap kinds >changed
cp zeros expected
printf '\001' | dd of=expected bs=1 seek=0 conv=notrunc 2>/dev/null
cmp changed expected
"$bin" trace "$pin" "$fixtures/trace.json" payload kinds kinds changed
reject 'wrong scalar trace change' trace "$pin" "$fixtures/trace.json" payload kinds kinds kinds
reject 'different trace data module' trace "$pin" "$fixtures/trace.json" bad kinds kinds changed
sed 's/wrong retail trace/accepted/' "$fixtures/trace.json" >bad
reject 'unexpected trace verdict' trace "$pin" bad payload kinds kinds changed
sed 's/^\[true/[false/' "$fixtures/trace.json" >bad
reject 'different linked sources or pages' trace "$pin" bad payload kinds kinds changed
