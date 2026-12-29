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
# Bind both helper ABIs to the observed CPU trace and generated proof
# bytes. The small image fixture concatenates the wrapper and the helper.
xxd -r -p "$here/../link_marks/crc.hex" > library.code
xxd -r -p "$here/../../crc64_machine/string.hex" > benchmark.code
xxd -r -p "$here/wrapper.hex" > library.caller
printf '{}\n' > library.core
: > benchmark.caller
: > benchmark.core
cat "$here/../crc64_progress.lean.inc" "$here/RankBase.lean.inc" > model
cat "$here/../crc64_progress.lean.inc" "$here/Legacy.lean.inc" > historical
for name in library benchmark; do
    facts="$here/$name.json"
    cat "$name.caller" "$name.code" > image
    jq '.machine' "$facts" > machine
    jq '{trace,steps,size}' "$facts" > trace
    jq '.+{machine:{}}' trace > collision
    : > selection
    if [ "$name" = library ]; then
        od -An -tu1 -v library.caller > bytes
        jq -s --slurpfile facts "$facts" '
           [range(0;length;4) as $i |
            .[$i] + 256*.[($i+1)] + 65536*.[($i+2)] + 16777216*.[($i+3)]] as $code |
           {entries:{"frame::crc64_xz":{base:$facts[0].start,code:$code}}}' bytes > selection
    fi
    for mode in progress historical; do
        if [ "$mode" = progress ]; then template=model; else template=historical; fi
        "$check" "$mode" "$name.code" "$facts" "$template" "$name.caller" image "$name.core" > packet
        # Reassemble the same packet from separate production observations.
        if [ "$mode" = progress ]; then kind=linked; else kind=linked-legacy; fi
        "$check" "$kind" "$name.code" machine "$template" selection image "$name.core" trace > linked
        cmp packet linked
        reject "$kind" "$name.code" machine "$template" selection image "$name.core" collision
        jq '.report' packet > fresh
        jq '.report | .words+=1' packet > stale
        mkdir proof
        if [ "$mode" = progress ]; then
            jq -ej '.base' packet > proof/RankBase.lean
            jq -er '.blocks[][0]' packet > labels
            while read -r first; do
                jq -ej --argjson i "$first" '.blocks[]|select(.[0]==$i)|.[2]' packet \
                    > "proof/RankBlock$first.lean"
            done < labels
            jq -ej '.source' packet > proof/Crc64Progress.lean
        else
            jq -ej '.base' packet > proof/Crc64Progress.lean
        fi
        "$check" archive fresh proof > saved
        "$check" archive fresh proof saved proof > replay
        cmp saved replay
        reject archive fresh proof stale proof
        mv proof prior
        cp -R prior proof
        echo >> prior/Crc64Progress.lean
        reject archive fresh proof saved prior
        if [ "$mode" = progress ]; then
            echo >> proof/RankBlock960.lean
            reject archive fresh proof
            mv prior/RankBlock960.lean proof/RankBlock960.lean
            rm proof/RankBase.lean
            reject archive fresh proof
        fi
        rm -r proof prior
        jq -cS 'del(.report)' packet > "$name-$mode.sources"
        jq -cS '.report' packet > "$name-$mode.receipt"
    done
    for edit in '.machine.function_start+=4' '.machine.function_bytes-=4' \
                '.machine.whole_routine_words-=1' '.machine.symbol="_missing"' \
                '.machine.image_sha256="missing"' '.trace[0]=0' '.trace[1]+=1' \
                '.trace[2]=.trace[3]' '.steps=257' '.size=16'; do
        jq "$edit" "$facts" > changed
        reject progress "$name.code" changed model "$name.caller" image "$name.core"
    done
    reject historical "$name.code" "$facts" historical "$name.caller" "$name.core" image
done
shasum -a 256 -c <<'SUMS'
2156c78fbc89406d4a8643e2b9425cde680f581c8dbfb0ad02aa37b2a3e104b6  library-progress.sources
bc62486f8bc400ffa3e25877d29751e99637f41e8ff165eef6d600c068352db8  library-historical.sources
a043616c4f35ab891ecc2c003446ca4507ff8b4e8547e3333b4c40ac9d40ebde  benchmark-progress.sources
ff08059693187c668a023b992b5d9355c4f46ecf9eac8cf85a75cf925c7eb5b5  benchmark-historical.sources
b8b0629d2957620536e1478ea428b92898d2e6002b2894c13538e28c8a2139fb  library-progress.receipt
57738798bfe9b21f26cc38faaccdb1f6c301898470c7c8362029d29fa1f449db  library-historical.receipt
274ee700a1077da351f281a13953bfb414baf6c3928a444cca6c1d7be34d8831  benchmark-progress.receipt
e379cba6fbf164e3c3bc10bd72ba5e6a3001f20ad2c558b64dabeb2732ea0243  benchmark-historical.receipt
SUMS
echo 'Matched CRC64 library and benchmark sources and receipts in both formats. Rejected 22 changed inputs and 16 trace or archive edits.'
if [ "$#" = 0 ]; then exit 0; fi
[ "$(digest < helper)" = 0ec00b999ee57e78d147789f01cb81aef0949907bf7ca4bf2dfd15f6c0d6747b ]
"$check" scan helper > ranks
jq -e '(.loops|length)==9 and .loops[3]==[615,637,633,14,13,".downThree"] and
       .loops[8]==[976,982,981,11,31,".one"]' ranks >/dev/null
printf '[86,1409286145,10,8]' > mutation
: > empty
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
