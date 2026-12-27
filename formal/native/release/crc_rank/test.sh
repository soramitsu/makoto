#!/bin/sh
# Pin the helper from the signed ARM64 release. All expected Lean digests
# were generated independently using the original rank and block builders.
set -eu
[ "$#" -le 1 ] || { echo 'usage: test.sh [SIGNED_IMAGE]' >&2; exit 2; }
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/crc-rank.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 1 ]; then dd if="$1" of="$tmp/helper" bs=1 skip=42380 count=3936 2>/dev/null; fi
cp -R "$here/src" "$here/Kamotsu.toml" "$tmp/"
cd "$tmp"
digest() { shasum -a 256 | cut -d ' ' -f1; }
"${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
check=./target/debug/crc_rank
reject() {
    if "$check" "$@" > partial 2> err || [ -s partial ]; then
        echo "unexpected rank acceptance: $*" >&2
        exit 1
    fi
}
# ADD/SUB x14,x14,#3, CMP x13,x14, B.NE to PC 0, RET.
printf '\316\015\000\221\277\001\016\353\301\377\377\124\300\003\137\326' > increment
printf '\316\015\000\321\277\001\016\353\301\377\377\124\300\003\137\326' > decrement
"$check" scan increment > up
"$check" scan decrement > down
jq -e '.loops==[[0,2,0,14,13,".upThree"]] and .rows=="⟨2,some ⟨2,0,14,13,.upThree⟩⟩,⟨0,none⟩,⟨0,none⟩,⟨1,none⟩"' up >/dev/null
jq -e '.loops==[[0,2,0,14,13,".downThree"]]' down >/dev/null
printf '\300\003\137\326' > no_loop
reject scan no_loop
cp increment missing
printf '\037\040\003\325' | dd of=missing bs=4 conv=notrunc 2>/dev/null
reject scan missing
echo 'Counted CRC loops checked in both directions. Missing loops and missing increments rejected.'
if [ "$#" = 0 ]; then exit 0; fi
[ "$(digest < helper)" = 0ec00b999ee57e78d147789f01cb81aef0949907bf7ca4bf2dfd15f6c0d6747b ]
"$check" scan helper > ranks
jq -e '(.loops|length)==9 and .loops[3]==[615,637,633,14,13,".downThree"] and
       .loops[8]==[976,982,981,11,31,".one"]' ranks >/dev/null
printf '[86,1409286145,10,8]' > mutation
: > empty
cat "$here/../crc64_progress.lean.inc" "$here/RankBase.lean.inc" > model
cat "$here/../crc64_progress.lean.inc" "$here/Legacy.lean.inc" > historical
"$check" chunks helper mutation model empty > proof
jq -e '(.blocks | length)==31 and .blocks[30][:2]==[960,24]' proof >/dev/null
[ "$(jq -jr '.base' proof | digest)" = b5811c7229edc7be7ea5eb54e80fd24bc65cca0bbe71e6ba51d6cb8e9fa8a6d5 ]
[ "$(jq -jr '.blocks[][2]' proof | digest)" = 6b25b6668c1eb688730caca7b3d9769e23087d06f69078508c5807ad9e046f64 ]
[ "$(jq -jr '.source' proof | digest)" = bad7cb3f1547c8c68fd8f182038db3d15160d15c65adfc7672c937d690537220 ]
"$check" legacy helper mutation historical empty > proof
[ "$(jq -jr '.base' proof | digest)" = c07cef2ad9e52767207c673365289e1f56ea71899bebd9eea663a7b8d48c4d32 ]
# B.NE to itself leaves a residual cycle. Jumping to word 285 bypasses
# the first counted loop's start at PC 284.
cp helper cycle
printf '\001\000\000\124' | dd of=cycle bs=4 seek=86 conv=notrunc 2>/dev/null
reject scan cycle
cp helper interior
printf '\035\001\000\024' | dd of=interior bs=4 conv=notrunc 2>/dev/null
reject scan interior
printf '[86,1409286145,10,10]' > equal
reject chunks helper equal model empty
printf '[984,1409286145,10,8]' > past
reject chunks helper past model empty
echo 'CRC64 ranks and 34 Lean sources matched. Cycle, interior entry and bad traces rejected.'
