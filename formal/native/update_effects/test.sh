#!/bin/sh
# Run the three stream routines against the release projection.
set -eu
export LC_ALL=C
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/test-update.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' INT HUP TERM
case $# in
    0) cp -R "$here/Kamotsu.toml" "$here/src" "$tmp/"
       "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
       tool=$tmp/target/debug/update_effects ;;
    1) case "$1" in /*) tool=$1 ;; *) tool=$PWD/$1 ;; esac ;;
    *) echo 'usage: test.sh [CHECKER]' >&2; exit 2 ;;
esac
cd "$tmp"
gzip -dc "$here/fixture/core.json.gz" >core
gzip -dc "$here/fixture/words.gz" >words
for f in ranges index linkage; do cp "$here/fixture/$f.json" "$f"; done
"$tool" fragment core >selected
shasum -a 256 -c - <<'EXPECTED'
6d429fca4c589fbd490e898cead33bc7496329ed2ebd55e198fae182d6dd6428  selected
EXPECTED
printf %s fe5503c7a7389d92a83d178ee852fb4f1eb308ee3cfb4d20d7141ccf2b4b9444 >digest
if [ -n "${MAKOTO_CORE_TABLES:-}" ]; then
    "$MAKOTO_CORE_TABLES" digest-no-spans core selected >resolved
    cmp digest resolved
fi
"$tool" compare core digest words ranges index linkage >got
cmp "$here/fixture/report.json" got

refuse() {
    status=0
    "$tool" "$@" >partial 2>error || status=$?
    if [ "$status" != 1 ] || [ -s partial ] || [ ! -s error ]; then
        echo "failed refusal: $*" >&2
        exit 1
    fi
}
# Original and substituted bytes are decimal. Check the original before
# each edit so that a layout change cannot silently move a control.
edit() {
    cp words altered
    test "$(od -An -tu1 -j "$1" -N1 words | xargs)" = "$2"
    printf '%b' "\\0$(printf '%03o' "$3")" | dd of=altered bs=1 seek="$1" conv=notrunc 2>/dev/null
    refuse compare core digest altered ranges index linkage
}
# Frame, state copy, mask, bound, back edge, canary and failure call.
edit 2096 255 254
edit 2161 4 0
edit 2201 21 17
edit 2217 1 5
edit 2221 255 251
edit 2285 125 121
edit 2328 58 59
# Prefix extent check, input register and result, including equality.
edit 5296 105 99
edit 5428 202 170
edit 5564 32 0
# Wide context counter, compressor target and vector stores.
edit 5545 0 4
edit 5673 80 84
edit 5813 1 5
edit 5841 130 134
edit 5909 5 1
edit 5913 106 110
for change in 'del(.[2])' '.[2]=.[3]' '.[0][1]+=4' '.[1][3]-=4' '.[3][2]=999999'; do
    jq "$change" ranges >bad
    refuse compare core digest words bad index linkage
done
jq '.imports[0][0]+=4' linkage >bad
refuse compare core digest words ranges index bad
jq '.patches[0][3]=2' index >bad
refuse compare core digest words ranges bad linkage
jq '.fns[20]=.fns[8]' core >bad
refuse fragment bad
refuse compare core selected words ranges index linkage
refuse compare core digest words ranges index linkage extra
echo 'Checked all 240 reachable update words, prefix refusal and 16 instruction changes.'
