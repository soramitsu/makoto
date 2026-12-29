#!/bin/sh
# Model the lazy pointer section and binding table outside the archived image.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$dir/"
    "${KAMOTSU:-kamotsu}" --package "$dir" build >&2
    bin=$dir/target/debug/boundary_bindings
else
    bin=$1
fi
digest() {
    if command -v sha256sum >/dev/null; then sha256sum "$1" | cut -c1-64
    else shasum -a 256 "$1" | cut -c1-64
    fi
}

reject() {
    reason=$1
    shift
    if "$bin" "$@" >"$dir/out" 2>"$dir/error"; then
        echo "accepted a change to $reason" >&2
        exit 1
    fi
    grep -Fxq "$reason" "$dir/error"
    test ! -s "$dir/out"
}

resolver=$here/resolver.json
stub=$here/free.json
test "$("$bin" resolver "$resolver")" = 192
test "$("$bin" resolver-controls "$resolver")" = 2
sed 's/3489661105/3489661104/' "$resolver" >"$dir/bad"
reject "changed ADRP" resolver "$dir/bad"
sed 's/dyld_stub_binder/missing/' "$resolver" >"$dir/bad"
reject "wrong storage resolver binding" resolver "$dir/bad"

# _free is slot 32. Its 8-byte initial value selects a 3-word helper.
printf '%0256d' 0 >"$dir/image"
cp "$dir/image" "$dir/changed"
printf '\114\350\003\000\001\000\000\000' >>"$dir/image"
printf '\110\350\003\000\001\000\000\000' >>"$dir/changed"
printf '\163\200\002\021\100_free\000\220\000' >"$dir/table"
test "$("$bin" helper "$stub" "$dir/image")" = 4295223372
test "$("$bin" stub "$stub" "$dir/table")" = 192
test "$("$bin" stub-controls "$stub" "$dir/table")" = 6
reject "wrong initial lazy pointer" helper "$stub" "$dir/changed"
sed 's/"patch": true/"patch": false/' "$stub" >"$dir/bad"
reject "wrong storage import _free" helper "$dir/bad" "$dir/image"
printf '\162\200\002\021\100_free\000\220\000' >"$dir/changed"
reject "wrong lazy binding _free" stub "$stub" "$dir/changed"

# Exact six independent edits of the retained allocation report.
"$bin" observations "$here/../reservation_words/allocation.json" >"$dir/edits"
test "$(digest "$dir/edits")" = fc1fb7ab91945e80a40b3a9b887123ab58b59b2743a0089bcb8dc20f9ccb9959
echo 'boundary bindings: resolver, _free, 384 bit changes, 8 metadata edits and 6 allocation edits passed'

# The test map reconstructs the pinned code and lazy slots in a sparse
# data file. It models the index and selected spans normally supplied
# by the image reader. It is deliberately not a runnable executable.
xxd -r "$here/fixtures/linked.hex" >"$dir/linked"
region() {
    dd if="$dir/linked" bs=1 skip="$1" count="$2" 2>/dev/null | xxd -p | tr -d '\n'
}
dd if="$dir/linked" bs=1 skip=28700 count=572 of="$dir/push" 2>/dev/null
test "$("$bin" push "$dir/push")" = 4576
printf '\000' >>"$dir/push"
if "$bin" push "$dir/push" >"$dir/out"; then exit 1; fi
test ! -s "$dir/out"
echo 'Matched all 143 push_row words and rejected 4,576 individual bit changes.'

# Only the two growth targets are used, so exercise them with one-word
# bodies. The caller and push_row are the full pinned encodings.
printf '[[4294970552,"%s"],[4294995996,"%s"],[4295205108,"c0035fd6"],[4295204160,"c0035fd6"]]\n' \
    "$(region 3256 1160)" "$(region 28700 572)" >"$dir/selected"
printf '{"patches":[]}\n' >"$dir/index"
"$bin" push-report "$dir/selected" "$dir/index" >"$dir/walk"
test "$(digest "$dir/walk")" = 2bed6082ec56999c954fd3e06ea3f43297e6d214c4f9a74f12dbf64c80abdf10
"$bin" push-controls "$dir/selected" "$dir/index" >"$dir/controls"
test "$(digest "$dir/controls")" = e5d53760376c830037d3f6f9f6ca2caf43a89f391fb42146f16410f25f038dca
printf '{"patches":[[4294995992]]}\n' >"$dir/index"
if "$bin" push-controls "$dir/selected" "$dir/index" >"$dir/out"; then exit 1; fi
test ! -s "$dir/out"
echo 'Replayed 45 push paths and rejected 25 focused changes.'

# Constant-vector bytes fill the entire __const test section. Recheck
# both edges, including an overlapping patch before the first byte.
printf '[[4294970552,"%s"]]\n' "$(region 3256 1160)" >"$dir/selected"
printf '{"segments":[[0]],"sections":[[0,16,4295223840,96,32,1]],"patches":[]}\n' >"$dir/index"
xxd -r -p >"$dir/vectors" <<'HEX'
5f5f54455854000000000000000000005f5f636f6e7374000000000000000000
07000000000000008027c496a10100000100000000000000070000000000
00008027c496a101000001000000000000006400000000000000c8000000
000000002c01000000000000f40100000000000001000000000000008127
c496a1010000
HEX
"$bin" refill-report "$dir/selected" "$dir/index" "$dir/vectors" >"$dir/generated"
test "$(digest "$dir/generated")" = a5dc6029bb4cda5bbd54f28e1a4f2a233103ed3b327acd49060fcde7cf0c3dff
"$bin" refill-controls "$dir/selected" "$dir/index" "$dir/vectors" >"$dir/generated"
test "$(digest "$dir/generated")" = e35367e6caae4dbeffdb09586224cc53fe79ee4c2c2901b38dec4666854d479e
sed 's/96,32,1/95,32,1/' "$dir/index" >"$dir/bad"
if "$bin" refill-report "$dir/selected" "$dir/bad" "$dir/vectors" >"$dir/out"; then exit 1; fi
test ! -s "$dir/out"
echo 'Verified 113 generator instructions, 12 constants and 20 focused changes.'

index="$here/fixtures/index.json"
{
    printf '[[4294970552,"%s"],[4294996568,"%s"],[4294973452,"%s"]' \
        "$(region 3256 1160)" "$(region 29272 772)" "$(region 6156 164)"
} >"$dir/spans"
cat "$dir/spans" >"$dir/selected"
echo ']' >>"$dir/selected"
"$bin" lifetime-controls "$dir/selected" "$index" "$dir/linked" >"$dir/body"
test "$(digest "$dir/body")" = 28162f6ce224b62965af73218aac49dc1c753ceb7e3eaa4944beb10f4f9e9fe8
printf '\001' | dd of="$dir/linked" bs=1 seek=344320 conv=notrunc 2>/dev/null
if "$bin" lifetime-report "$dir/selected" "$index" "$dir/linked" >"$dir/out" 2>"$dir/error"; then exit 1; fi
grep -Fxq 'wrong initial lazy pointer' "$dir/error"
xxd -r "$here/fixtures/linked.hex" >"$dir/linked"
printf ',[4294995996,"%s"],[4294974128,"%s"],[4295204264,"%s"],[4295205108,"%s"],[4295204160,"%s"]]\n' \
    "$(region 28700 572)" "$(region 6832 136)" "$(region 236968 344)" \
    "$(region 237812 4)" "$(region 236864 4)" >>"$dir/spans"
"$bin" reservation "$index" "$dir/spans" "$dir/linked" >"$dir/layout"
test "$(digest "$dir/layout")" = 34387220b410666842b345e5c58fe5176041115e6c0d9fcdeffdc4a15055dd10
echo 'Matched the destructor, incoming calls and complete reservation layout.'
"$bin" storage "$index" "$dir/spans" "$dir/linked" >"$dir/storage"
test "$(digest "$dir/storage")" = b14b6af6a7385978e9689315c7c4d890f9963af949b3551abd53657b775d3cc1
test "$("$bin" storage-controls "$index" "$dir/spans" "$dir/linked")" = 37
echo 'Verified all five imported helpers, 32 metadata edits and five function fixups.'

# The bounded caller can be checked independently of the deferred
# kernel. The public bridge reader additionally requires both callees.
dd if="$dir/linked" bs=1 skip=3256 count=1160 of="$dir/caller" 2>/dev/null
"$bin" bridge-caller "$dir/caller" >"$dir/transfer"
test "$(digest "$dir/transfer")" = e702590ac8a35cf51571891a81c664c2b697721369b275051bf930318cb137fc
"$bin" bridge-caller-controls "$dir/caller" >"$dir/transfer"
test "$(digest "$dir/transfer")" = 962d3091c4aa0d592516747e2719dfc9c0715f39c659501e7fa36ac42eb2934c
printf '\000\000\000\224' | dd of="$dir/caller" bs=1 seek=788 conv=notrunc 2>/dev/null
if "$bin" bridge-caller "$dir/caller" >"$dir/out"; then exit 1; fi
test ! -s "$dir/out"
if "$bin" bridge-report "$dir/spans" "$index" >"$dir/out"; then exit 1; fi
test ! -s "$dir/out"
echo 'Verified 13 direct calls, 19 branches, 290 covered caller words and 61 focused changes.'
