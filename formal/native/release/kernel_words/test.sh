#!/bin/sh
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
case $# in
    0|2) ;;
    *) echo 'usage: test.sh [HeaderWordStore.lean FrameWordRange.lean]' >&2; exit 2 ;;
esac
tmp=$(mktemp -d "${TMPDIR:-/tmp}/word-interfaces.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 2 ]; then cp "$1" "$tmp/header"; cp "$2" "$tmp/frame"; fi
cp -R "$here/src" "$here/Kamotsu.toml" "$tmp/"
cd "$tmp"
"${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
check=./target/debug/kernel_words
reject() {
    if "$check" "$@" > partial 2> err || [ -s partial ]; then
        echo 'accepted invalid word-store evidence' >&2
        exit 1
    fi
}
digest() { shasum -a 256 "$1" | cut -d ' ' -f1; }
# STR x2, [x8,x1] must be unique and match the instruction in the image.
printf '\002\151\041\370' > code
printf '\001\151\041\370' > altered
printf '[4096,0,4096]' > layout
cat code code > duplicate
echo '{"image_sha256":"wrong"}' > receipt
for mode in header frame; do
    "$check" mutate "$mode" code code layout > packet
    tail -c 4 packet | cmp - altered
    head -n 1 packet | jq -e --arg h "$(digest altered)" '.pc==4096 and .image_sha256==$h and .expected==165' >/dev/null
    reject mutate "$mode" altered code layout
    reject mutate "$mode" duplicate duplicate layout
    reject replace "$mode" code layout
    reject axioms "$mode" code
    reject bind "$mode" code layout receipt
done
echo 'Word-store edit, stale image, ambiguous store and axiom checks passed.'
[ "$#" = 2 ] || exit 0
"$check" replace header header "$here/../header_word_store_kernel.lean.inc" > fixed
"$check" replace frame frame "$here/../frame_word_range_kernel.lean.inc" > variable
[ "$(digest fixed)" = b0298aa6e00a2eba295873c70c56405f04d38aec9b30d9b0557c1071ffaee760 ]
[ "$(digest variable)" = fa379a7c001b167dae6486349f2361cd30926ceec32fc856f4cdcf3ca6d8a634 ]
"$check" interface header header "$here/HeaderWordStoreInterface.lean.inc" > original
"$check" interface frame variable "$here/FrameWordRangeInterface.lean.inc" > comparison
[ "$(digest original)" = 8384762c45d10c3be32c782fbf6ba0119e270a80db8644057a08832504752292 ]
[ "$(digest comparison)" = 72365c9270c1102eed5df8eb4a4deae49e019e0c85fe1b1803bdd1ef44f400d7 ]
reject control header header "$here/HeaderWordStoreControl.lean.inc"
reject control frame frame "$here/FrameWordRangeControl.lean.inc"
echo 'Fixed and variable offset proof and interface digests matched.'
