#!/bin/sh
set -eu

here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
temp=$(mktemp -d)
trap 'rm -rf "$temp"' EXIT
if [ "$#" = 0 ]; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$temp/"
    "${KAMOTSU:-kamotsu}" --package "$temp" build >&2
    bin=$temp/target/debug/progress_goals
else
    bin=$1
fi

digest() {
    shasum -a 256 | cut -d ' ' -f 1
}

reject() {
    if "$bin" "$@" > "$temp/rejected" 2> "$temp/errors"; then
        echo 'Unexpected acceptance' >&2
        exit 1
    fi
    test ! -s "$temp/rejected"
}

# Entries from the release image 7d46fe7a...0848d. Both expected hashes
# come from the independent generators before the Makoto port.
cat >"$temp/widths" <<'JSON'
[["payload::length_size",105,31484,44],["payload::varint_width",132,36136,88],["payload::prefix_width",133,36180,132]]
JSON
xxd -r -p >"$temp/code" <<'HEX'
20010034200080523f0002f1a300005428fc4ed321fc47d300040091a8ffffb5c0035fd600018052c0035fd6
1f0002f103010054e80300aa2000805209fd4ed308fd47d300040091a9ffffb5c0035fd620008052c0035fd6
20010034200080523f0002f1a300005428fc4ed321fc47d300040091a8ffffb5c0035fd600018052c0035fd6
HEX
printf image > "$temp/image"
set -- "$here/../progress.lean.inc" "$temp/image"
"$bin" widths "$temp/widths" "$temp/code" "$@" > "$temp/check"
expected=d6c0d869a5e46f2660fb44b736fd076b8bdf04254620a7e66c28561d9ca51539
test "$(tail -n +2 "$temp/check" | digest)" = "$expected"
head -1 "$temp/check" | jq -e --arg hash "$expected" \
    '.obligation_sha256 == $hash and (.entries | length == 3) and .entries["payload::varint_width"].max_instructions_including_ret == 41' >/dev/null
sed 's/length_size/other/' "$temp/widths" > "$temp/change"
reject widths "$temp/change" "$temp/code" "$@"
# Delete the unique CBNZ, then add a second CBNZ.
xxd -p "$temp/code" | tr -d '\n' | sed 's/a9ffffb5/00000000/' | xxd -r -p > "$temp/change"
reject widths "$temp/widths" "$temp/change" "$@"
xxd -p "$temp/code" | tr -d '\n' | sed 's/1f0002f1/a9ffffb5/' | xxd -r -p > "$temp/change"
reject widths "$temp/widths" "$temp/change" "$@"

cat >"$temp/empty" <<'JSON'
[40552,1023,[[47188,"___stack_chk_fail"],[47200,"_bzero"],[47212,"_memcpy"],[47224,"_memmove"]],[40580,41952]]
JSON
xxd -r -p > "$temp/code" <<'HEX'
f44fbea9fd7b01a9fd430091090280522900a072300000f0107a42f900023fd6ff4340d1ff4300d1e00308aa280000f0
087d42f9080140f9a8831ef8e8ff9f521300088be9230091283d4091eaf79f9200e4006f2b010a8b60f1bf3d60f5bf3d
60f9bf3d60fdbf3d4a0101b141ffff5400e4006f00f1833d01e4006f00f5833d00f9833d01f907fd1ff90fb91ff91f79
1ff93f39e1230091e2ff9f525a0600947f0200397f1200f8a8835ef8290000f0297d42f9290140f93f0108ebc1000054
ff434091ff430091fd7b41a9f44fc2a8c0035fd646060094
HEX
set -- "$here/../EmptyProgress.lean.inc" "$temp/image"
"$bin" empty "$temp/empty" "$temp/code" "$@" > "$temp/check"
expected=7dc2868309489d70dacb81636a1fee45a51bf1458486306b1bd78c053b86a73f
test "$(tail -n +2 "$temp/check" | digest)" = "$expected"
head -1 "$temp/check" | jq -e --arg hash "$expected" \
    '.proof_sha256 == $hash and .entries["text::empty"].instruction_bound_including_ret == 7207' >/dev/null
sed 's/1023/1022/' "$temp/empty" > "$temp/change"
reject empty "$temp/change" "$temp/code" "$@"
reject empty "$temp/empty" "$temp/image" "$@"
echo "Release width and empty progress goals passed"

# Replay the compact state proposal, independently of the scalar proof.
printf '[35552]\n' > "$temp/prefix"
xxd -r -p "$here/prefix.hex" > "$temp/code"
set -- "$here/../acyclic_progress_prefix.lean.inc" "$temp/image" "$here/prefix.lean.inc"
"$bin" prefix "$temp/prefix" "$temp/code" "$@" > "$temp/check"
expected=92f1de6dad6be3a5f918a7357d9b4fbbbc4858d4821feea441c577f2feb97269
test "$(tail -n +2 "$temp/check" | digest)" = "$expected"
head -1 "$temp/check" | jq -e --arg hash "$expected" --arg image "$(digest < "$temp/image")" \
    --arg code "$(digest < "$temp/code")" \
    '.source_sha256 == $hash and .image_sha256 == $image and .code_sha256 == $code and
     .start == 35552 and .abstract_states == 303 and .bound == 131 and .shift_mutation == 35640' >/dev/null

# Reject a cycle, a jump into the middle of the loop, an unknown callee,
# an out-of-body jump, and a misaligned entry.
for word in 00000014 0a000014 00000094 ffffff17; do
    sed "1s/.*/$word/" "$here/prefix.hex" | xxd -r -p > "$temp/change"
    reject prefix "$temp/prefix" "$temp/change" "$@"
done
printf '[35553]\n' > "$temp/change"
reject prefix "$temp/change" "$temp/code" "$@"
echo "Compact prefix ranks and five controls passed"

# One cyclic routine and one caller of it. Calls to the same instruction
# as the return address pay for both visits, while a conditional branch
# takes the maximum. Also include a tail transfer, a stack probe and both
# returning and nonreturning imports.
cat > "$temp/layout" <<'JSON'
{"entries":[4096,4104,4116,4120,4124,4132,4136,4140],"imports":[8192,8204],"probes":[4140],"stops":[8204]}
JSON
xxd -r -p > "$temp/code" <<'HEX'
02000094c0035fd6410000541f2003d5c0035fd601000094c0035fd602000094c0035fd600000014f8ffff1700023fd6f4030094f6030094c0035fd6
HEX
set -- "$here/Bounds.lean.inc" "$temp/code"
"$bin" transitive "$temp/layout" "$temp/code" "$@" > "$temp/check"
expected=227084391ea28fb10248e392d9648e817d02cf72662001eb0dbedd3e402d4deb
test "$(tail -n +2 "$temp/check" | digest)" = "$expected"
head -1 "$temp/check" | jq -e --arg hash "$expected"     '.proof_sha256==$hash and .instructions_in_proof==11 and
     .costs==[[4096,5],[4104,3],[4116,3],[4120,1],[4136,4],[4140,3]]' >/dev/null
"$bin" local "$temp/layout" "$temp/code" "$@" > "$temp/check"
expected=8887980ef31fe5e428fdb3d8352b064eb3de851e7d5b86939bea866fb609cc2c
test "$(tail -n +2 "$temp/check" | digest)" = "$expected"
head -1 "$temp/check" | jq -e --arg hash "$expected"     '.proof_sha256==$hash and .instructions_in_proof==13 and
     .costs==[[4096,2],[4104,3],[4116,2],[4120,1],[4124,2],[4136,1],[4140,3]]' >/dev/null
for change in '.entries[1]+=1' 'del(.entries[1])' '.entries[2]=4104' '.imports=[]'               '.probes=[]' '.probes=[4144]' '.stops=[8196]'; do
    jq "$change" "$temp/layout" > "$temp/change"
    reject local "$temp/change" "$temp/code" "$@"
    reject transitive "$temp/change" "$temp/code" "$@"
done
printf '{"entries":[4096],"imports":[],"stops":[],"probes":[]}' > "$temp/one"
for word in 00000014 1f2003d5 01000094 0000; do
    echo "$word" | xxd -r -p > "$temp/change"
    reject local "$temp/one" "$temp/change" "$@"
    reject transitive "$temp/one" "$temp/change" "$@"
done
echo "Local and transitive bounds and cyclic exclusions passed"
