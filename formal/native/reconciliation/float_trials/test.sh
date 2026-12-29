#!/bin/sh
# Compare complete decoder, generator and binary16 outputs with the old
# reference and sample ten full state traces at their original offsets.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
trap 'exit 1' HUP INT TERM
if test "$#" = 0; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$dir/"
    "${KAMOTSU:-kamotsu}" --package "$dir" build >&2
    bin="$dir/target/debug/float_trials"
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$dir"
cp "$here/fixtures/clauses.json" .
reject() {
    rc=0
    "$bin" "$@" >out 2>err || rc=$?
    test "$rc" = 1 && test ! -s out && test -s err || exit 1
}
digest() {
    shasum -a 256 "$1" | cut -c1-64
}
"$bin" forms clauses.json >forms
test "$(digest forms)" = 356f02d3a7e64cfd8160ed4bee4b7f6f4b5dbd2fbba91ada1e52280893c5c3e0
jq -e 'length==129 and ([.[]|select(.valid)]|length)==83' forms >/dev/null
"$bin" programs clauses.json >programs
test "$(digest programs)" = 96fe780961698ab93d42fdeee70d2ffdb4e5bc7ee05ca06c56e4602d3262db15
"$bin" reference clauses.json >answers
test "$(digest answers)" = de8ec3ab76c292feb820aa2c25f16830d6abf51d3c1f4f6c2c75e7c188bcdeec
test "$("$bin" binary16 clauses.json answers)" = 1310720

# Original offsets within the labelled stream. Supply the mode flag before
# each count and instruction array. Each trace also includes the reset state.
add_packet() {
    if test "$3" = binary16; then
        printf '\001\000\000\000'
    else
        printf '\000\000\000\000'
    fi
    dd if=programs bs=1 skip="$1" count="$2" 2>/dev/null
}
{
    add_packet 9 20 selector
    add_packet 38 28 disabled
    add_packet 8519 104 move
    add_packet 12852 184 from_fp
    add_packet 40512 188 from_fp
    add_packet 81204 196 from_fp
    add_packet 124350 288 to_fp
    add_packet 159595 48 sticky
    add_packet 159652 2020 binary16
    add_packet 11240021 676 binary16
} >batch
"$bin" predict clauses.json batch >results
test "$(digest results)" = 4e79bbc60ce5b6385e9c442e81d4ff186be0c3a498638ede525fa8bcdeb8e5a4

for edit in '.[:-1]' '.+[.[0]]' '.[0][2]=.[1][2]' '.[0][2]|=.[0:-1]+"1"' \
        '.[0][2]|=.[0:12]+"1"+.[13:]' '.[0][0]+=1' '.[0][1]="bad"' 'reverse'; do
    jq -c "$edit" clauses.json >bad
    reject forms bad
done
# Unknown opcode, MOVZ and MOVK to XZR, continuation after an exception,
# malformed count, invalid answer mode and a truncated instruction.
for packet in 0000000001000000ffffffff 00000000010000001f0080d2 00000000010000001f0080f2 \
        00000000070000000f0080d20f00baf20f421bd5108080d250111ed54300201e000080d2 \
        0000000000000000 0200000001000000000080d2 0000000001000000000080; do
    printf %s "$packet" | xxd -r -p >bad
    reject predict clauses.json bad
done
head -c 11796471 answers >bad
reject binary16 clauses.json bad
cp answers bad
printf '\001' | dd of=bad conv=notrunc 2>/dev/null
reject binary16 clauses.json bad
cp answers bad
printf '\000' | dd of=bad bs=1 seek=11796479 conv=notrunc 2>/dev/null
reject binary16 clauses.json bad
printf '\000' >>answers
reject binary16 clauses.json answers
echo 'Checked 129 forms, 6,381 programs, ten full traces and 1,310,720 binary16 conversions.'
