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
cp -R "$here/Kamotsu.toml" "$here/src" "$tmp/"
"${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
check=$tmp/target/debug/controls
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
stale 'unexpected instruction at +0x4' container "$image" "$core"
stale 'ambiguous read_signed mutation site' scalar --image "$image" --core "$core"
