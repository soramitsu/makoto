#!/bin/sh
# Exercise the native checked source generator before independent Lean replay.
set -eu
[ "$#" -le 1 ] || { echo 'usage: test.sh [SIGNED_IMAGE]' >&2; exit 2; }
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/return-sites.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 1 ]; then cp "$1" "$tmp/archive"; fi
cp -R "$here/src" "$here/Kamotsu.toml" "$tmp/"
cd "$tmp"
"${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
check=./target/debug/return_sites
digest() { shasum -a 256 | cut -d ' ' -f1; }
reject() {
    if "$check" "$@" > partial 2> errors || [ -s partial ]; then
        echo "unexpected acceptance of changed $1 inputs" >&2
        exit 1
    fi
}
: > empty

# Two observed A64 pair words, with their independently computed SP depths.
printf '\375\173\007\251\375\173\107\251' > pair
printf '\200\000\000\000\200\000\000\000' > depths
echo '{"base":0,"file":0,"functions":[[0,8]]}' > layout
"$check" pairs pair layout "$here/PairImage.lean.inc" depths > paired
head -1 paired | jq -e '.save==1 and .restore==1 and .sites==[[0,2835839997,128,false],[4,2840034301,128,true]]' >/dev/null
grep -q 'checked ⟨4,2835839997,128,true⟩ = false' paired
reject pairs pair layout "$here/PairImage.lean.inc" empty
dd if=pair of=stores bs=4 count=1 2>/dev/null
cat stores stores > changed
reject pairs changed layout "$here/PairImage.lean.inc" depths
grep -q "expected both store-pair and load-pair instructions" errors

# Thirteen linked instructions with all seven store opcodes and a repeated
# encoding. Keep the LLVM text independent of the bytes read by the checker.
echo 'a77a29fcac4a2b38fd7bbfa923150038e8c30079a9831ff8a8f31b38e8930178c0035fd6fd7b07a9000500ade00301ada77a29fc' | xxd -r -p > code
echo '{"base":0,"file":0,"functions":[[0,52]]}' > layout
cat > listing <<'ASM'
0: str d7, [x21, x9, lsl #3]
4: strb w12, [x21, w11, uxtw]
8: stp x29, x30, [sp, #-0x10]!
c: strb w3, [x9], #0x1
10: strh w8, [sp, #0x60]
14: stur x9, [x29, #-0x8]
18: sturb w8, [x29, #-0x41]
1c: sturh w8, [sp, #0x19]
20: ret
24: stp x29, x30, [sp, #0x70]
28: stp q0, q1, [x8]
2c: stp q0, q0, [sp, #0x20]
30: str d7, [x21, x9, lsl #3]
ASM
model="$here/StoreMutations.lean.inc"
"$check" stores code layout "$model" listing > checked
head -1 checked | jq -e '.instructions==13 and .stores==12 and .distinct_encodings==12 and
  .by_opcode=={str:2,strb:2,stp:4,strh:1,stur:1,sturb:1,sturh:1} and
  [.controls[].pc]==[0,4,8,8,12] and
  [.controls[].changed_word]==[4230572711,942394028,2831121405,2847899645,939533603]' > /dev/null
[ "$(tail -n +2 checked | jq -j '.[0]' | digest)" = d4362e1a02db30852c14c567d082d71708d897752fd7ee7ebd577ac7dfcf2d42 ]
[ "$(tail -n +2 checked | jq -j '.[1]' | digest)" = 2efcc03c02c8dcde086b21f16944390866eece309823f20e41966400cea1439b ]
for edit in '1d' '2p' '1s/d7/d6/' '2s/w11/x11/' '3s/stp/stx/' '3s/x29, //' '3s/#-0x10/x3/' '5s/#0x60/#bad/'; do
    sed "$edit" listing > bad
    reject stores code layout "$model" bad
done
reject stores code layout empty listing
reject stores empty layout "$model" listing

# MOVZ; BL to a second function; tail B back to the first.
printf '\000\000\200\122\001\000\000\224\376\377\377\027' > calls
echo '{"base":0,"file":0,"functions":[[0,8],[8,4]],"imports":[],"batches":[0]}' > layout
certificate() {
    jq -cn --arg image "$(digest < "$1")" --arg a "$(head -c 8 "$1" | digest)" --arg b "$(tail -c 4 "$1" | digest)" \
      '{image_sha256:$image,routines:[{start:0,machine_sha256:$a},{start:8,machine_sha256:$b}]}' > cert
}
certificate calls
"$check" frames calls layout "$here/PhysicalCalls.lean.inc" cert > linked
head -1 linked | jq -e '.direct_calls==1 and .tail_calls==1' >/dev/null
grep -Fq '⟨e0,e1,1,⟨4,2483027969,8,true⟩⟩,⟨e1,e0,0,⟨8,402653182,0,false⟩⟩' linked
for edit in '.routines[0].machine_sha256="bad"' '.routines[1].start=0' '.image_sha256="other"'; do
    jq -c "$edit" cert > wrong
    reject frames calls layout "$here/PhysicalCalls.lean.inc" wrong
done
# Even after updating both digests, an unknown branch target is invalid.
printf '\000\000\200\122\004\000\000\224\376\377\377\027' > changed
certificate changed
reject frames changed layout "$here/PhysicalCalls.lean.inc" cert
grep -q "direct transfer to unknown entry at 0x4" errors

echo '{"batch":3,"ids":[9,10]}' > ids
"$check" registers empty ids empty empty > verified
grep -q '^import LinkRoutines3$' verified
[ "$(grep -c '^theorem keep' verified)" -eq 2 ]
echo '156' > entries
"$check" writes empty entries "$here/WritebackImage.lean.inc" empty > writes
[ "$(digest < writes)" = 5b8ca3e3c453db183f47b188ce668ef2a939637cf6de726d0632c1cd55a74583 ]

echo '{"image_sha256":"sample","routines":[{"start":8}]}' > abi
echo 'controlled proof fixture' > source
jq -cn --arg receipt "$(digest < abi)" --arg pin "$(digest < source)" \
  '{image_sha256:"sample",starts:[0,8],coverage:{image_sha256:"sample",source_receipt_sha256:$receipt,proof_sha256:$pin}}' > coverage
"$check" loans source coverage empty abi > loans
grep -q 'linkedBytes : Contract e1 ' loans
for edit in '.starts=[0]' '.coverage.image_sha256="other"' '.coverage.source_receipt_sha256="other"'; do
    jq -c "$edit" coverage > wrong
    reject loans source wrong empty abi
done
reject loans empty coverage empty abi
grep -q "different native image or ABI argument proof" errors

if [ -f archive ]; then
    pin=$(digest < archive)
    [ "$pin" = 7d46fe7a4e7144d98399eb103f6a0c0c2c9e2b92cea69ee861d52e2e8c00848d ]
    # Use only the two selected prologues in the archived __text interval.
    echo '{"base":40552,"file":40552,"functions":[[40552,1368],[41920,460]],"probes":[40580,41952]}' > layout
    jq -cn --arg image "$pin" '{image_sha256:$image,sites:[{start:40552,save:40596},{start:41920,save:41964}]}' > guards
    "$check" probes archive layout "$here/StackProbes.lean.inc" guards > probed
    [ "$(tail -n +2 probed | digest)" = 42baefc8963822bb96c93df31dd31e9be7f8ad79356fdb30874fb81585eac12e ]
    for edit in '.sites[1].save=41960' '.sites=[]' '.image_sha256="other"'; do
        jq -c "$edit" guards > wrong
        reject probes archive layout "$here/StackProbes.lean.inc" wrong
    done
    grep -q "stack guard closure belongs to another image" errors
fi
echo 'Verified linked transfer, X30 pair, register, store, writeback and call-loan generators.'
