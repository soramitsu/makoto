#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" -eq 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    bin=$work/target/debug/simd_trials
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
# Digests from the independent instruction interpreter, including the
# count, code words, reset state and all 111 words after each step.
check() {
    want=$1
    shift
    "$bin" "$@" > out
    test "$(shasum -a 256 out | cut -d' ' -f1)" = "$want"
}
check 40c4bf0dae33845ff05a496d4041edc63e6ffaf6107ffc25d9989c671a4c8840 seeds
mv out seeds
i=0
for want in 22b025167f6bc96194d801902c190a04a40bff7b9a4919dab9fbee179ad5e9e2 \
            1a8f86a104c46ca80389214fa36afdb90a1f337e70d92237cc9f28802b03b6a5 \
            cb9b9646b5022a58f9d66a7e1ba84e4fd2555769486f235be3e44255f10a0d6d \
            3a4321b9ac00ec3765b94cd740225dddca07b261652147b71652b6360440c5b3; do
    dd if=seeds of=start bs=120 count=1 skip="$i" 2>/dev/null
    dd if=seeds of=last bs=120 count=1 skip="$((3-i))" 2>/dev/null
    {
        cat start
        printf '2084224e000000003300000000000000' | xxd -r -p
        cat start
        printf '3020221e000000007b00000000000000' | xxd -r -p
        cat last
    } > request
    check "$want" program request
    i=$((i+1))
done
printf '2084224e000000007e02000000000000' | xxd -r -p > exception.bin
check a915b88493c2efd3dc10710770a92e72adfec278904e453891902dda76305b23 invalid exception.bin
check 0fa6bb1aa45be0b87f237cc9c9694a303df8465f3447378697c0b51a3c1b6127 disabled exception.bin
printf '2084224e3020221e30e4221e' | xxd -r -p > opcodes
asm=$here/observer.s.in
host=$here/observer.c.in
check 204db566b118b45b3dea2c6b7fc5b1306ea91073af28e36fb81631d21def8862 observer opcodes "$asm" "$host"
refuse observer opcodes "$host" "$asm"
printf '2184224e' | xxd -r -p > destination
refuse observer destination "$asm" "$host"
refuse observer seeds "$asm" "$host"
refuse program exception.bin
refuse invalid request
head -c 391 request > short
refuse program short
printf '00000000010000000000000000000000' | xxd -r -p > wide
refuse disabled wide
cat start wide last > bad
refuse program bad
# An all-zero seed takes 15 setup instructions, then six per row.
dd if=/dev/zero of=full bs=1 count=$((120+82*136)) 2>/dev/null
"$bin" program full > out
test "$(wc -c < out)" -eq $((508*892))
dd if=/dev/zero bs=136 count=1 2>/dev/null >> full
refuse program full
echo 'Matched AdvSIMD observer sources, four full state traces, traps and program bounds.'

# Historical producer fields and replacement sources are distinct pins.
"$bin" oracles "$here/oracles.json" "$here/../../../.." > recorded
jq -e --slurpfile plan "$here/oracles.json" '. == $plan[0].recorded' recorded >/dev/null
jq '.sources["std/binary_conversion.mkt"]="00"' "$here/oracles.json" > bad
refuse oracles bad "$here/../../../.."

# Verify each conversion selector, its lane count and the three families
# of integer and floating-point results against pre-port fixtures.
"$bin" forms "$here/converters.json" > conversion
jq -Sc '.[0]' conversion > forms
jq -Sc '.[1]' conversion > rejected
test "$(shasum -a 256 forms | cut -c1-64)" = 6917d75a1df554b3ad12f20b83b780c643a3c04408835ff12630765983076f8b
test "$(shasum -a 256 rejected | cut -c1-64)" = 23acb7cc58417c7c244da156139b17455a92e1cd1f2ceaa4f72214b503c28c63
jq -c 'map(select(.to_float | not))' forms > fixed
check 30ca18a9e16cca8c2ccbb5f118856bd1c37284e89bc0f1d082b163b370924136 answers forms
check 19220508ed678d45f47e4c4dae42ea3d3873f3db1adf9f3e1d93c78e5456ffb2 merge forms
check 7340f8a3536950c13554b6504fd111a1d84b0f58eb12bc4decd6b3c5b1053ad0 controls fixed 0
check 64d1b4125311de7425595676d4e53cc4accca929f1b7168fe59145405cc4c2a3 exceptions fixed 0
check ee9556ae3705184ee2b3711c063e98fb7120c53d9554b0053d5a32dc53656938 sweep forms 0 1
check 001a1365ed43745d732a70ec892488fe7813a282824f4f9935ea9c5970fc72e4 sweep forms 0 4
check a9555605ff8e06537b804b6101fce66d228c64ba78a03a874ba54f8fcb2a2dd5 sweep forms 0 8
check 7a5c1b863af29ca57fd33ab853f89494a162e678ae911c75225e69885f4189ac sweep forms 65535 1
check 85a260b419b2554d10fa340dece3142143208bd426546cb885fb47ac2864cfce sweep forms 65520 4
check e3c61a6259fabc48f284affbabfdc5682ba5a196048832b1543487ad5abbd837 sweep forms 65520 8
jq '.[0][2]="wrong"' "$here/converters.json" > bad
refuse forms bad
jq '.[1]=.[0]' forms > bad
refuse answers bad
refuse controls forms 0
refuse exceptions fixed 3
refuse sweep forms 0 2
refuse sweep forms 1 8

# Two identical active tags yield one disabled trap. Split 65 paired
# requests into a full page and one single-request program.
printf '0100000000000000' | xxd -r -p > traps
cat exception.bin exception.bin exception.bin >>traps
check 56cd59c0b4e384ef129a9409ba9f39214d18c5a3be1bb2cba9a76cfc7a475540 traps traps
dd if=seeds of=pair bs=120 count=1 2>/dev/null
dd if=seeds of=answer bs=120 count=1 skip=1 2>/dev/null
n=0
while [ "$n" -lt 65 ]; do
    cat exception.bin answer >> pair
    n=$((n+1))
done
check d8d6b69c7a9278445288c9fa30aa8dc543a90c0cfdf7fbfb75c8fdf401b6fbdc groups pair
refuse groups short
refuse traps exception.bin
echo 'Checked 96 conversion forms, 12 reserved words, all rounding directions and paged half sweeps.'
