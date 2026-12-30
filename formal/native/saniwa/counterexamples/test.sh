#!/bin/sh
# The portable checks use small, non-executable byte strings. With a
# matched library and Core, replay all six proof files through Lean too.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
if [ "$#" -ne 0 ] && [ "$#" -ne 2 ]; then
    echo "usage: $0 [IMAGE CORE]" >&2
    exit 2
fi
if [ "$#" -eq 2 ]; then
    image=$(realpath "$1")
    core=$(realpath "$2")
fi
tmp=$(mktemp -d "${TMPDIR:-/tmp}/saniwa-controls.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ -n "${MAKOTO_COUNTEREXAMPLES:-}" ]; then
    tool=$(realpath "$MAKOTO_COUNTEREXAMPLES")
else
    cp -R "$here/Kamotsu.toml" "$here/src" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    tool=$tmp/target/debug/counterexamples
fi
cd "$tmp"
refuse() {
    if "$tool" "$@" > out 2> err || [ -s out ]; then
        echo "unexpected output for $1" >&2
        exit 1
    fi
    grep -q 'invalid counterexample' err
}

# Four unrelated bytes around the selected word must survive unchanged.
printf 'AB\015\006\200\122CD' > raw
printf 'AB\355\005\200\122CD' > changed
printf '{"case":0,"entries":{"encoder::start":[4096,2,20]}}' > ranges
# The index in the table is relative to the function start.
dd if=/dev/zero of=prefix bs=16 count=1 2>/dev/null
cat prefix raw > input
cat prefix changed > expected
"$tool" patch "$here/entry.json" ranges input > output
head -1 output | jq -e '.pc==4112 and .replacement=="0x528005ed"' >/dev/null
tail -n +2 output | cmp expected -
refuse patch "$here/entry.json" ranges raw
refuse patch "$here/entry.json" ranges expected
jq '.entries["encoder::start"][2]=19' ranges > short
refuse patch "$here/entry.json" short input

echo '{"case":6,"observed":2}' > observation
test "$("$tool" source "$here/tails.json" observation)" = 1
echo '{"case":6,"observed":1}' > observation
refuse source "$here/tails.json" observation
echo '{"side":"wrapper","values":[1,2]}' > observation
test "$("$tool" abi "$here/tails.json" observation)" = '[1,2,2,2,2,2,2,2,2]'
echo '{"side":"enum","values":["compact"]}' > observation
test "$("$tool" abi "$here/tails.json" observation)" = '["compact","Extra"]'
echo '{"side":"callee","values":[]}' > observation
refuse abi "$here/tails.json" observation

for group in guards widths tails padding crc-step entry; do
    table="$here/$group.json"
    jq '[.cases[] | ["False",42,3,["a0len","a1","a2"],true]]' "$table" > sample
    "$tool" render "$table" sample > test.lean
    test "$(grep -c '^theorem ' test.lean)" = "$(jq '.cases|length' "$table")"
    jq '.[0:-1]' sample > short
    refuse render "$table" short
    if [ "$#" -eq 2 ]; then
        MAKOTO_COUNTEREXAMPLES="$tool" sh "$here/../verify.sh" --controls "$group" "$image" "$core" "$tmp/$group"
    fi
done
echo 'Saniwa counterexample fixtures and refusal checks passed'
