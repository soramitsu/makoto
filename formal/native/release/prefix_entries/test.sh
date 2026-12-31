#!/bin/sh
# Reconstruct the archived proposal from its instruction words. The
# independent slot_paths tests check the proposal and all the Lean terms.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/prefix-entries.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    entries=$tmp/target/debug/prefix_entries
elif [ "$#" = 1 ]; then
    entries=$(CDPATH='' cd -- "$(dirname "$1")" && pwd -P)/$(basename "$1")
else
    exit 2
fi
cd "$tmp"
reject() {
    if "$entries" "$@" >partial 2>err || [ -s partial ]; then
        echo "accepted or emitted partial evidence for $*" >&2
        exit 1
    fi
    grep -q 'invalid linked prefix evidence' err
}
if sh "$here/../prefix_slots.sh" image core >partial 2>err; then
    exit 1
else
    [ "$?" = 2 ] && [ ! -s partial ] && grep -q '^usage:' err || exit 1
fi

fixture=$here/../slot_paths/prefixes.json
mkdir out
words() {
    jq -r "$1" "$fixture" | xargs printf '%08x\n' |
        sed -E 's/^(..)(..)(..)(..)$/\4\3\2\1/' | xxd -r -p
}
words '.routines[].code[]' >image
echo '{}' >core
echo '{"payload::finish_field":0,"payload::put_span":1,"text::write":2}' >ids
cp ids lengths
cp ids buffers
echo '[[0,35256,0,580],[1,36956,580,488],[2,41128,1068,572]]' >ranges
echo '{"imports":[[47208,"_memcpy"],[47212,"_memcpy"]]}' >links
"$entries" metadata | jq -e '.base == 35256 and (.imports|length) == 2' >/dev/null
"$entries" field >body
words '.routines[0].code[]' | cmp - body
"$entries" operands >operands
words '.routines[2].code | .[65],.[67],.[68],.[69]' | cmp - operands

jq '.routines[0]|{seen,stores:.rows}' "$fixture" >observed
cp "$here/../field_paths/partition.lean.inc" partition
jq '.routines[0].partitions[1:]' "$fixture" >widths
jq '.routines[2].fixed' "$fixture" >fixed
writer() {
    kind=$1 i=$2
    "$entries" "$kind" >body
    words ".routines[$i].code[]" | cmp - body
    "$entries" "$kind-preflight" | jq -e '.memcpy == 0' >/dev/null
    "$entries" "$kind-tail" >request
    jq -e --slurpfile f "$fixture" ".memcpy == 47212 and .code == \$f[0].routines[$i].code" request >/dev/null
    "$entries" "$kind-zero" >arg
    printf '[%s,false,%s]' "$3" "$4" | cmp - arg
    "$entries" "$kind-positive" >arg
    printf '[%s,true,%s]' "$3" "$4" | cmp - arg
    jq ".routines[$i].seen[:-1]" "$fixture" >"$kind.preflight"
    jq ".routines[$i].seen[-1:]" "$fixture" >"$kind.tail"
    jq ".routines[$i] | [.seen[:1], .paths]" "$fixture" >"$kind.paths"
    jq ".routines[$i] | [\"\", .calls[0] + [.seen[:2]]]" "$fixture" >"$kind.zero"
    jq ".routines[$i] | [\"\", .calls[1] + [.seen[-2:]]]" "$fixture" >"$kind.positive"
}
writer span 1 false 464
writer text 2 true 548
"$entries" claims >claims
hash() { shasum -a 256 <"$1" | cut -d ' ' -f1; }
jq -e --slurpfile f "$fixture" --arg img "$(hash image)" --arg core "$(hash core)" \
    '.routines == $f[0].routines and .image_sha256 == $img and .core_sha256 == $core' claims >/dev/null
echo 'example : True := by trivial' >out/PrefixSlots.lean
jq --rawfile model out/PrefixSlots.lean --arg proof "$(hash out/PrefixSlots.lean)" '[$model, ({
    image_sha256,core_sha256,proof_sha256:$proof,
    entries:{"payload::finish_field":.routines[0],"payload::put_span":.routines[1],"text::write":.routines[2]}
} | .entries[] |= (.pc as $pc | {start:$pc,indirect_store_pcs:(.static | map(.+$pc))}))]' claims >packet
"$entries" receipt >result
head -n1 result | grep -Fx "{'payload::finish_field': 4, 'payload::put_span': 4, 'text::write': 7}" >/dev/null
sed '1d' result | jq -e --slurpfile p packet '. == $p[0][1]' >/dev/null
changed() {
    cp "$1" original
    jq "$2" original >"$1"
    reject "$3"
    mv original "$1"
}
changed buffers '."text::write"=0' text
changed lengths '."payload::put_span"=2' span
changed ranges '.[1][3]=486' span
changed ranges '.[2][3]=276' operands
changed links '.imports[1][1]="_memmove"' span-tail
changed links '.imports[1][0]+=4' text-tail
changed observed '.seen+=[580]' claims
changed span.paths '.[0]+=[17]' claims
changed text.positive '.[1][2]+=[572]' claims
changed packet '.[1].entries["text::write"].start+=4' receipt
changed packet '.[1].entries["payload::put_span"].indirect_store_pcs[0]+=4' receipt
changed packet '.[0]+="--changed"' receipt
for key in proof_sha256 image_sha256 core_sha256; do
    changed packet ".[1].$key=\"\"" receipt
done
echo 'Matched all three prefix proposals and rejected changed selections, copy targets, visits and digests'
