#!/bin/sh
# Check source generation on synthetic inputs without requiring a signed image.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/batch-controls.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cp -R "$here/Kamotsu.toml" "$here/src" "$tmp/"
cd "$tmp"
"${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
checker=./target/debug/batch_controls
refuse() {
    if "$checker" "$@" > out 2> err || [ -s out ]; then
        echo "accepted invalid input or published a partial module" >&2
        exit 1
    fi
}
carry="$here/../reconciliation/CarryControls.lean.in"
pay="$here/../reconciliation/PayControls.lean.in"
dd if=/dev/zero of=c bs=716 count=1 2>/dev/null
dd if=/dev/zero of=p bs=748 count=1 2>/dev/null
# Digests from the independent generators on zero-filled instruction arrays.
"$checker" carry c "$carry" > module
head -1 module | jq -e '(.faults|length)==3 and (.semantic|length)==6' >/dev/null
test "$(tail -n +2 module | shasum -a 256 | cut -d' ' -f1)" = bdfe951250cad446be227587663ee5fd330ec46261713f3f701c89ae9b35fde4
"$checker" pay p "$pay" > module
head -1 module | jq -e '(.faults|length)==4 and (.semantic|length)==13' >/dev/null
test "$(tail -n +2 module | shasum -a 256 | cut -d' ' -f1)" = 74508feda8f749496a15dfb00908fd73454ea471606fd6bff55eb0a5c9c466e4
refuse carry p "$carry"
refuse pay c "$pay"
{ printf '\377\303\001\321'; tail -c +5 c; } > same
refuse carry same "$carry"
{ printf '\377\003\002\321'; tail -c +5 p; } > same
refuse pay same "$pay"
printf '@TESTS@@TESTS@' > repeated
refuse pay p repeated
printf '(.more x)' > entry
printf '(.ret a)' > iteration
test "$("$checker" tree entry)" = '(some <| .more x)'
printf '\001\000\000\000\377\377\377\377' > raw
printf '@BYTES@\n@WORDS@\n@ENTRY@ @ITERATION@\n' > template
"$checker" image raw template entry iteration > module
hash=$(shasum -a 256 raw | cut -d' ' -f1)
head -1 module | jq -e --arg h "$hash" '. == {bytes:8,words:2,sha256:$h}' >/dev/null
tail -n +2 module > actual
cat > expected <<'LEAN'
1, 0, 0, 0, 255, 255, 255, 255
0x1, 0xffffffff
(some <| .more x) (some <| .ret a)
LEAN
cmp expected actual
head -c 7 raw > short
refuse image short template entry iteration
refuse image raw template entry iteration extra
refuse image raw repeated entry iteration
echo 'Checked 26 controls, tree and image rendering, and eight refusals'
