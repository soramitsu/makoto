#!/bin/sh
# Exercise all 66 extension selectors on the archived register seeds.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
trap 'exit 1' HUP INT TERM
if test "$#" = 0; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$dir/"
    "${KAMOTSU:-kamotsu}" --package "$dir" build >&2
    bin="$dir/target/debug/vector_extra"
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$dir"
reject() {
    rc=0
    "$bin" "$@" >out 2>err || rc=$?
    test "$rc" = 1 && test ! -s out && test -s err || exit 1
}
digest() {
    shasum -a 256 "$1" | cut -c1-64
}
cp "$here/fixtures/words.json" words
xxd -r -p "$here/fixtures/seeds.hex" >seeds
# The 66 extension words trap on the reference CPU. Add one successful
# conversion and one rejected conversion. Both controls preserve V0.
awk '{for(i=0; i<68; i++) print (i==66 ? "0000000000000000" : "0100000000000000") $0}' \
    "$here/fixtures/seeds.hex" | xxd -r -p >hardware
test "$(digest hardware)" = 6d56998c57ab899300f636c0942cb7bccbad6754b9b3d4d01b13a2701ffe6d56
"$bin" words seeds hardware seeds >result
test "$(digest result)" = ad1dbbb022641781ff617326ee5c640df51b759968a4f2a5d43b6349f052ce06

for edit in '.[1]=.[0]' '.[0][0]=4294967296' '.[0][2]="bfbad"' '.[0][2]="sm3bad"' \
        '.[0][2]="sm4bad"' '.[0][3]=2' '.[0][4]=3' '.[66][4]=2' '.[67][4]=1' '.[:-1]'; do
    jq -c "$edit" words >bad
    reject bad seeds hardware seeds
done
# The first byte is the fault indicator. Offset 8 starts the returned
# register frame. The first control's result starts at 66*128+8.
for change in '0 00' '0 02' '8 ff' '8448 01' '8456 ff' '8576 00'; do
    cp hardware bad
    set -- $change
    printf %s "$2" | xxd -r -p | dd of=bad bs=1 seek="$1" conv=notrunc 2>/dev/null
    reject words seeds bad seeds
done
head -c 360 seeds >short
reject words short hardware seeds
reject words seeds hardware short
head -c 34815 hardware >short
reject words seeds short seeds
# Drop the expected conversion labels so a state-dependent fault is
# checked separately from conversion admission.
jq -c '.[66][4]=0 | .[67][4]=0' words >ordinary
: >none
"$bin" ordinary seeds hardware none >out
cmp result out
cp hardware bad
printf '\001' | dd of=bad bs=1 seek=8448 conv=notrunc 2>/dev/null
reject ordinary seeds bad none
echo 'Checked 66 AdvSIMD extension selectors, four hardware frames and six BF16 frames.'
