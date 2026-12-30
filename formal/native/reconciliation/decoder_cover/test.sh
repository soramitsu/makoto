#!/bin/sh
# Keep the full cardinalities, one empty group, a partial final page and the
# Thumb cases spread across each of the three independent input tables.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    reader=$work/target/debug/decoder_cover
else
    reader=$(CDPATH='' cd "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$work"

jq -nr 'range(3909) | "⟨\"zdecode_\(.)\",\"zexecute_\(.)\"⟩"' > rows
jq -nr 'range(3909;3939) | "if fn = \"zdecode_\(.)\" then some true"' > leaves
for i in 0 1 2; do
    jq -nr --argjson i "$i" 'range($i;24;3) | "⟨\"zdecode_\(.)\",0,.it,[]⟩"' > "it$i"
done
jq -nc 'def rows(a;b): [range(a;b) | {target:"zdecode_\(.)"}];
    {A64:rows(24;3939),A32:[],T16:rows(0;24)}' > data
run() {
    "$reader" "$@" "$here/SemanticsDecodeNames.lean.in" \
        "$here/SemanticsDecodeChunk.lean.in" "$here/SemanticsDecodeTables.lean.in"
}
run data rows leaves it0 it1 it2 > modules
# Exact module bytes, sorted by key as in the independent generator fixture.
jq -cS . modules > sorted
test "$(shasum -a 256 sorted | cut -d' ' -f1)" = 8d2f7140e363dec0da58fc1756dd3a502f11da41fcd42517ab7d866c29b8c30e
jq -e 'length == 14 and (.SemanticsDecodeTables | contains("Covers false sourceA32")) and
    (.SemanticsDecodeTables | contains("Covers true sourceT16"))' modules >/dev/null

refuse() {
    rc=0
    run "$@" > output 2> errors || rc=$?
    test "$rc" = 1 && test ! -s output && grep -q 'invalid decoder cover' errors || exit 1
}
for change in 'del(.A64[0])' '.A64 += [.T16[0]]' '.T16[1]=.T16[0]' \
              '.A64[2].target = "unknown"' 'del(.T16[5].target)'; do
    jq "$change" data > bad
    refuse bad rows leaves it0 it1 it2
done
sed '1d' rows > bad
refuse data bad leaves it0 it1 it2
sed '1s/3909/0/' leaves > bad
refuse data rows bad it0 it1 it2
sed '1s/\.it/.normal/' it0 > bad
refuse data rows leaves bad it1 it2
refuse data rows leaves it0 it1 it0
echo "Decoder covers matched and invalid joins were rejected."
