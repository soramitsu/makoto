#!/bin/sh
# Exercise the fixture observer without accepting a host-supplied proof.
set -eu
native=$(CDPATH='' cd -- "$(dirname "$0")/.." && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/frame-closed-test.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
work=$(CDPATH='' cd "$work" && pwd -P)
. "$native/release/literal_tools.sh"
case "$#" in
    0) machine=$(literal_build frame_closed) ;;
    1) machine=$(CDPATH='' cd -- "$(dirname "$1")" && pwd -P)/$(basename "$1") ;;
    *) echo 'usage: test.sh [frame_closed]' >&2; exit 2 ;;
esac
cd "$work"
observe() {
    "$machine" verify "$1" "$2" "$3" "$4" crc "$native/core_axioms.lean.inc"
}
reject() {
    status=0
    observe "$@" > partial 2> reason || status=$?
    test "$status" -eq 1 && test ! -s partial && test -s reason
}
cat > names <<'END'
in_place_and_prepared_frames_agree
checksum_and_alignment
invalid_output_is_atomic
rejects_malformed_frames
streamed_header_and_checksum
streamed_header_uses_the_protocol_payload_limit
segmented_checksum_has_identical_crc_across_each_join
inspect_header_bounded
END
jq -Rn '{fns:[inputs | {name:{module:"frame",name:.},ret:"Unit",params:[],requires:[],effects:[]}]}' < names > core
printf '__TEXT\000\000\000\000\000\000\000\000\000\000/usr/lib/libSystem.B.dylib___stack_chk_guard' > image
test "$(wc -c < image)" -eq 60
for i in 0 1 2 3 4 5 6 7; do
    printf '\000\000\200\122\300\003\137\326' >> image
done
echo '{"segments":[[0,0,124,0,124,5,5]],"dylibs":[[16,42]],"patches":[[4096,42,60,1,0]]}' > index
echo '[[8192,""]]' > crc
jq -n '[range(8) | [.,60+8*.,60+8*.,8]]' > ranges
observe image core index ranges > packet
jq -e '.[1] | length==7 and all(.[]; .reachable_words==2 and .mutation_checks==2 and .assumes==[])' packet >/dev/null
"$machine" observe image core index ranges crc > traces
jq -e 'length==7 and all(.[]; .visits==2 and .seen==[0,1] and .calls==[] and .observed==[] and .crc==[])' traces >/dev/null
echo '{"fid":0,"site":{"start":60,"allocation":16,"save":60,"branch":64,"frameDepth":8,"fp_offset":-8}}' > invalid-site
status=0
"$machine" guard image core index ranges crc invalid-site > partial 2> reason || status=$?
test "$status" -eq 1 && test ! -s partial && test -s reason
jq '.fns |= .[:5]' core > legacy
observe image legacy index ranges > packet
jq -e '.[1]|length==5' packet >/dev/null
for rule in '.fns[0].ret="Bool"' '.fns[1].requires=[1]' '.fns[2].params=[1]' \
            '.fns[3].effects=["fs"]' '.fns[4].name = .fns[5].name' '.fns |= .[:6]'; do
    jq "$rule" core > changed
    reject image changed index ranges
done
jq '.patches[0][3]=2' index > changed
reject image core changed ranges
jq '.[0][2]=120' ranges > changed
reject image core index changed
cp image changed
printf '\040' | dd of=changed bs=1 seek=60 conv=notrunc 2>/dev/null
reject changed core index ranges
echo 'Checked both closed fixture sets and ten refusal cases.'
