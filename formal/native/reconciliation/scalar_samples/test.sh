#!/bin/sh
# Exercise the complete observer generator without an installed Arm model.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$dir/"
    "${KAMOTSU:-kamotsu}" --package "$dir" build >&2
    bin="$dir/target/debug/scalar_samples"
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$dir"
cp "$here/fixtures/"* .
reject() {
    rc=0
    "$bin" "$@" >out 2>err || rc=$?
    test "$rc" = 1 && test ! -s out && test -s err || exit 1
}
driver() {
    "$bin" driver "$1" "$here/driver.c.in" "$here/enums.json" abi.h "$2"
}
bad_driver() {
    reject driver "$1" "$here/driver.c.in" "$here/enums.json" abi.h "$2"
}

# The independent generator supplied both hashes. The cases cover both
# instruction sets, all six enums, signed GMP arguments and dynamic sbits.
"$bin" inputs targets.json >requests.bin
test "$(wc -c <requests.bin)" -eq 743424
test "$(shasum -a 256 requests.bin | cut -c1-64)" = efa41242bc46f26c25411df042a81b6d4b0c772efaf3769e020aa833b714b9d9
driver targets.json model.c >driver.c
test "$(shasum -a 256 driver.c | cut -c1-64)" = 8db39c11d0ca14d1d9a96b74ff4a913c2e1703b1cc84d694da84ec74381cb45d
for edit in 's/uint64_t zR30;/uint64_t zR31;/' 's/zSP_EL0;/zSP_EL1;/' \
        's/bool zSPESampleInFlight;/int zSPESampleInFlight;/' \
        's/zLogicalOp_AND/zLogicalOp_ORR/' '/^unit zexecute_aarch64_unit/d'; do
    sed "$edit" model.c >bad.c
    bad_driver targets.json bad.c
done
for edit in 'reverse' '.[0][1][3][2]="bits(12)"' '.[0][1][2][0]="missing"' \
        '.[0][1][0][3]="sail_int"' '.[0][1][5][3]="float"'; do
    jq -c "$edit" targets.json >bad.json
    bad_driver bad.json model.c
done
for edit in '.[0][1][0][0]="unknown"' '.[0][1][4][2]="bits(129)"' \
        '.[0][1][4][2]="bits(-1)"' '.[0][1][4][2]="bits(x)"' \
        '.[0][1]+=.[0][1]' '.[0][0]="zexecute_bad\n"' '.[1]=.[0]' '[]'; do
    jq -c "$edit" targets.json >bad.json
    reject inputs bad.json
done
# One 34-word post-state per request. Report every changed word in the
# first bad frame, and preserve the target and trial at the last byte.
dd if=/dev/zero of=expected bs=52224 count=11 2>/dev/null
test "$("$bin" difference targets.json expected expected)" = '[]'
cp expected actual
printf '\200' | dd of=actual bs=1 seek=574463 conv=notrunc 2>/dev/null
test "$("$bin" difference targets.json expected actual)" = '["zexecute_aarch64_widening_64",191,[[33,"0x0","0x8000000000000000"]]]'
printf '\017' | dd of=actual bs=1 seek=0 conv=notrunc 2>/dev/null
printf '\001' | dd of=actual bs=1 seek=16 conv=notrunc 2>/dev/null
test "$("$bin" difference targets.json expected actual)" = '["zexecute_aarch32_flags",0,[[0,"0x0","0xf"],[2,"0x0","0x1"]]]'
printf '\000' >>actual
reject difference targets.json expected actual
: >actual
reject difference targets.json expected actual
echo 'Checked 2,112 scalar requests, generated observer, declarations and post-state diagnostics.'
