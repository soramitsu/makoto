#!/bin/sh
# Replay the four linked write_length instructions at their original PC
# and use copies at disjoint synthetic addresses for the inventory checks.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/test-loops.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cp -R "$here/Kamotsu.toml" "$here/src" "$tmp/"
"${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
cd "$tmp"
checker=./target/debug/length_loops
template=$here/../saniwa/length_loop_claim.lean.inc
jq -cn '["encoder::write_length","encoder::write_count","encoder::write_tag",
  "payload::length_size","payload::write_length","payload::write_count","payload::write_tag",
  "payload::varint_width","payload::prefix_width","payload::put_prefix",
  "payload::finish_field","payload::put_span","text::write"] |
  to_entries | map([.value,16056+.key*32,.key*32,if .key<10 then 16 else 32 end])' > rows
i=0
while [ "$i" -lt 26 ]; do
    printf '\215\375\116\323\214\375\107\323\153\005\000\221\255\377\377\265'
    i=$((i+1))
done > code
"$checker" code rows "$template" > result
jq -e 'length==16 and .["encoder::write_length/length-loop-1"].value==12 and
       .["text::write/length-loop-2"].address==16456' result >/dev/null
jq -r '.["encoder::write_length/length-loop-1"].proposition' result > lean
test "$(shasum -a 256 < lean | cut -d ' ' -f 1)" = cb685e0653ab29ffc6e049aa8204661aa676ce6fc50c2ebfb41896115fa0fcff
# A different shift remains a candidate. Lean must see the new raw word.
cp code changed
printf '\115' | dd of=changed bs=1 seek=2 conv=notrunc 2>/dev/null
"$checker" changed rows "$template" > result
jq -e '.["encoder::write_length/length-loop-1"].proposition | startswith("let w0 : Nat := 3545103757\n")' result >/dev/null
reject() {
    if "$checker" "$1" "$2" "$template" >partial 2>error || [ -s partial ]; then
        echo 'invalid instruction inventory accepted or partial goals emitted' >&2
        exit 1
    fi
    grep -q 'unexpected inventory' error
}
printf '\000' | dd of=changed bs=1 seek=3 conv=notrunc 2>/dev/null
reject changed rows
for edit in '.[0][3]=32' '.[0][0]="other"' '.[0][2]=9999' '.[:-1]' '.+.[0:1]'; do
    jq -c "$edit" rows > bad
    reject code bad
done
echo 'Checked 16 loop propositions, a changed shift and six inventory rejections'
