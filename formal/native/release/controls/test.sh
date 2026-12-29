#!/bin/sh
# Small, platform-independent ARM64 fixtures. With an archive, also run
# the independent Lean and machine evaluators on the signed release.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
case $# in
    0) ;;
    2) image=$1; core=$2 ;;
    *) echo 'usage: test.sh [SIGNED_IMAGE SIGNED_CORE]' >&2; exit 2 ;;
esac
tmp=$(mktemp -d "${TMPDIR:-/tmp}/release-controls.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ -n "${MAKOTO_CONTROLS:-}" ]; then
    check=$(CDPATH='' cd "$(dirname "$MAKOTO_CONTROLS")" && pwd)/$(basename "$MAKOTO_CONTROLS")
else
    cp -R "$here/Kamotsu.toml" "$here/src" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    check=$tmp/target/debug/controls
fi
reject() {
    if "$check" "$@" > "$tmp/partial" 2> "$tmp/error" || [ -s "$tmp/partial" ]; then
        echo 'accepted invalid mutation evidence' >&2
        exit 1
    fi
}
digest() { shasum -a 256 "$1" | cut -d ' ' -f1; }
(
    cd "$tmp"
    cases=$here/cases.json
    # Re-encode BL to a lower import address without changing other words.
    dd if=/dev/zero of=original bs=392 count=1 2>/dev/null
    printf '\272\013\000\224' >> original
    echo '{"group":"memory","index":0,"text":[0,4096,396],"entries":{"payload::finish_field":[3,4096,396]},"imports":{"_memcpy":4096}}' > meta
    "$check" edit "$cases" meta original > packet
    head -n 1 packet | jq -e '.pc==4488 and .fid==3 and .index==0' >/dev/null
    head -c 392 original > expected
    printf '\236\377\377\227' >> expected
    tail -c 396 packet | cmp - expected
    reject edit "$cases" meta expected
    grep -q 'negative control changed at 0x1188' error
    # Two copies of the instruction make the mutation site ambiguous.
    printf '\003\025\000\070\003\025\000\070' > ambiguous
    echo '{"group":"scalar","index":0,"text":[0,4096,8],"entries":{"payload::write_word":[1,4096,8]}}' > meta
    reject edit "$cases" meta ambiguous
    grep -q 'ambiguous write_word mutation site' error
    # Keep function extents separate from section ranges and file offsets.
    echo '{"text":0,"sections":[[0,0,4096,64,128,1]]}' > index
    echo '[[0,4128,160,32]]' > ranges
    echo '{"fns":[{"name":{"module":"payload","name":"finish_field"}}]}' > core
    echo '{"imports":[[200,"_memmove"],[400,"_memmove"]]}' > links
    "$check" context index ranges core memory links > linked
    jq -e '.imports._memmove==200 and (.bindings|length)==2' linked >/dev/null
    jq '.imports|=reverse' links > stale
    reject context index ranges core memory stale
    jq '.+{index:0}' linked > request
    "$check" observe "$cases" request original > packet
    head -n 1 packet | jq -e '.tool=="field" and .args.base==4128 and (.args.imports|length)==2' >/dev/null
    dd if=original of=slice bs=1 skip=160 count=32 2>/dev/null
    tail -c 32 packet | cmp - slice
    for edit in '.entries["payload::finish_field"][2]=36' '.text[0]=395' '.index=8'; do
        jq "$edit" request > stale
        reject observe "$cases" stale original
    done

    # A bound or a side chosen by the interpreter would invalidate the progress control.
    echo '{"index":0,"group":"progress","sides":[{"id":1},{"id":2}]}' > pair
    "$check" pair "$cases" pair > plans.json
    jq -e '.original.id==1 and .original.witness[1] and ."too-small".id==1 and
           ."too-small".bound==1 and ."self-branch".id==2 and (."self-branch".witness[1]|not)' plans.json >/dev/null
    jq '.sides[0].bound=5' pair > stale
    reject pair "$cases" stale
    for edit in '.progress[0].tests[1][2]=2' '.progress[0].tests[2][1]=false' '.progress[0].tests[2][3]=true'; do
        jq "$edit" "$cases" > other
        reject pair other pair
    done
    jq '.group="frame"' pair > frame
    "$check" pair "$cases" frame > plans.json
    jq -e '.original.name=="original_payload_start" and .changed.name=="changed_payload_start"' plans.json >/dev/null
    jq '.sides[0].name="other"' frame > stale
    reject pair "$cases" stale
    jq -n '{binders:"",claim:"true",vars:[],memory:true,extra:[],lines:[]} as $side |
        {index:0,group:"scalar",sides:[$side,$side]}' > sample
    "$check" scalar "$cases" sample > source
    for edit in '.sides[0].memory=false' '.sides[1].extra=["other"]' '.sides+=.sides'; do
        jq "$edit" sample > stale
        reject scalar "$cases" stale
    done
    jq '.frame|to_entries|map({index:.key,pc:(4*.key),before:.value.before,after:.value.after})' "$cases" > sites
    "$check" receipt "$cases" sites original core source > report
    sed '1d' report | jq -e --arg image "$(digest original)" --arg core "$(digest core)" --arg source "$(digest source)" \
        '.image_sha256==$image and .core_sha256==$core and .proof_sha256==$source and
         .controls.payload_start.arguments==[0,1] and .controls.extend_crc.pc==4' >/dev/null
    for edit in 'reverse' '.[0].after=1' '.[1].pc=3' '.[1:]'; do
        jq "$edit" sites > stale
        reject receipt "$cases" stale original core source
    done
    for group in forward checksum memory container; do
        jq --arg g "$group" '{group:$g,results:(.[$g]|to_entries|map({index:.key,pc:100,before:2,after:3,error:.value.reason}))}' "$cases" > facts
        "$check" judge "$cases" facts > accepted
        jq '.results[0].error=null' facts > bad
        reject judge "$cases" bad
        jq '.results|=reverse' facts > bad
        reject judge "$cases" bad
        if [ "$group" != container ]; then
            jq '.results[0].error="unrelated rejection"' facts > bad
            reject judge "$cases" bad
        fi
    done
)
echo 'Checked observer ranges, progress bounds, memory assumptions and frame receipts.'
echo 'Checked ARM64 branch retargeting, stale and ambiguous sites, and four rejection inventories.'
[ "$#" = 2 ] || exit 0
[ "$(digest "$image")" = 7d46fe7a4e7144d98399eb103f6a0c0c2c9e2b92cea69ee861d52e2e8c00848d ]
[ "$(digest "$core")" = 0634f9612946ea10e07ad570ba506a08a607c50bd3a64cea68db1776d5713e59 ]
run=$here/../controls.sh
"$run" forward "$image" "$core" > "$tmp/forward"
[ "$(digest "$tmp/forward")" = 0293593a98518554698e1419c78463c8f636aa1c2000bdaa725fc72bc637c2af ]
"$run" checksum "$image" "$core" > "$tmp/checksum"
[ "$(digest "$tmp/checksum")" = 23fed59dc02697abac20d63946b0a565495e68fd61309cd7dde2c784ff0964d3 ]
"$run" frame "$image" "$core" "$tmp/frame"
[ "$(digest "$tmp/frame/FramePrimitiveMutations.lean")" = bf96893e4fe41b7ee4a09559cec092e43bef47e2be203d77d766bd748e614e32 ]
"$run" progress "$image" "$core" "$tmp/progress"
[ "$(digest "$tmp/progress/original/ProgressWitness.lean")" = 72298e0b2ee048c4f03963295b77f716d33832e3e12175f810991fc224f8d6d2 ]
[ "$(digest "$tmp/progress/self-branch/ProgressWitness.lean")" = c0f08b7edbcfe85e317667797a2dc7e20adc5b53d6f10e2f75704bf1b1248e8c ]
[ "$(digest "$tmp/progress/too-small/ProgressWitness.lean")" = 67b06a6790c3e59bd7e241f8d500d7940a6f748f2a4a85a2c0612a1c8632d7f8 ]
"$run" crc "$image" --core "$core"
# These controls specify a different historical layout. Preserve its failures.
stale() {
    expected=$1; shift
    if "$run" "$@" > "$tmp/out" 2> "$tmp/why"; then exit 1; fi
    grep -Fq "$expected" "$tmp/why"
}
stale 'negative control changed at 0x8b40' memory "$image" "$core"
stale 'invalid linked prefix check' container "$image" "$core"
stale 'ambiguous read_signed mutation site' scalar --image "$image" --core "$core"
