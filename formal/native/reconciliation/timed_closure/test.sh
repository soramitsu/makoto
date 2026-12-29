#!/bin/sh
# Archived measurements are optional. Use independent modeled inputs here.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$dir/"
    "${KAMOTSU:-kamotsu}" --package "$dir" build >&2
    bin=$dir/target/debug/timed_closure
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

# A modeled Rust closure with the actual 16 ranges and tuple layout.
# Keep these encodings independent of both the Makoto and Lean readers.
audit=$here/..
awk '
    BEGIN { digits="0123456789abcdef" }
    { for (i=1;i<=NF;i++) {
        for (j=7;j>=1;j-=2) {
            h=index(digits,substr($i,j,1))-1
            l=index(digits,substr($i,j+1,1))-1
            printf "\\0%03o",16*h+l
        }
    } }
' >"$dir/octets" <<'WORDS'
d102c3ff a90857f6 a9094ff4 a90a7bfd 910283fd aa0803f3 6f00e400 ad0203e0
ad0103e0 ad0003e0 f9400008 f81d03a8 d100c3a8 f85d03b4
529ffff5 910003e0 aa1403e1 52800002 529fffe3 94000b1d f81c03a0 381c83a1
f81d03b5 381d83bf eb15001f 54001fa1 72001c3f 54001f61 529ffff5 910003e0
aa1403e1 529fffe2 321f3fe3 94000b0f f81c03a0 381c83a1 f81d03b5 381d83bf
eb15001f 54001de1 72001c3f 54001da1 910003e0 aa1403e1 321f3fe2 529fffa3
72a00043 94000b01 f81c03a0 381c83a1 529fffe8 f81d03a8 381d83bf eb08001f
54001c01 72001c3f 54001bc1 910003e0 aa1403e1 529fffa2 72a00042 321e3fe3
94000af2 f81c03a0 381c83a1 529fffe8 f81d03a8 381d83bf eb08001f 54001a21
72001c3f 540019e1 910003e0 aa1403e1 321e3fe2 529fff63 72a00083 94000ae3
f81c03a0 381c83a1 529fffe8 f81d03a8 381d83bf eb08001f 54001841 72001c3f
54001801 910003e0 aa1403e1 529fff62 72a00082 529fff43 72a000a3 94000ad3
f81c03a0 381c83a1 529fffe8 f81d03a8 381d83bf eb08001f 54001641 72001c3f
54001601 910003e0 aa1403e1 529fff42 72a000a2 529fff23 72a000c3 94000ac3
f81c03a0 381c83a1 529fffe8 f81d03a8 381d83bf eb08001f 54001441 72001c3f
54001401 910003e0 aa1403e1 529fff22 72a000c2 321d3fe3 94000ab4 f81c03a0
381c83a1 529fffe8 f81d03a8 381d83bf eb08001f 54001261 72001c3f 54001221
910003e0 aa1403e1 321d3fe2 529ffee3 72a00103 94000aa5 f81c03a0 381c83a1
529fffe8 f81d03a8 381d83bf eb08001f 54001081 72001c3f 54001041 910003e0
aa1403e1 529ffee2 72a00102 529ffec3 72a00123 94000a95 f81c03a0 381c83a1
529fffe8 f81d03a8 381d83bf eb08001f 54000e81 72001c3f 54000e41 910003e0
aa1403e1 529ffec2 72a00122 529ffea3 72a00143 94000a85 f81c03a0 381c83a1
529fffe8 f81d03a8 381d83bf eb08001f 54000c81 72001c3f 54000c41 910003e0
aa1403e1 529ffea2 72a00142 529ffe83 72a00163 94000a75 f81c03a0 381c83a1
529fffe8 f81d03a8 381d83bf eb08001f 54000a81 72001c3f 54000a41 910003e0
aa1403e1 529ffe82 72a00162 529ffe63 72a00183 94000a65 f81c03a0 381c83a1
529fffe8 f81d03a8 381d83bf eb08001f 54000881 72001c3f 54000841 910003e0
aa1403e1 529ffe62 72a00182 529ffe43 72a001a3 94000a55 f81c03a0 381c83a1
529fffe8 f81d03a8 381d83bf eb08001f 54000681 72001c3f 54000641 910003e0
aa1403e1 529ffe42 72a001a2 529ffe23 72a001c3 94000a45 f81c03a0 381c83a1
529fffe8 f81d03a8 381d83bf eb08001f 54000481 72001c3f 54000441 910003e0
aa1403e1 529ffe22 72a001c2 52884803 72a001e3 94000a35 f81c03a0 381c83a1
528849e8 f81d03a8 381d83bf eb08001f 54000281 72001c3f 54000241
a94007e0 a9410fe2 a94217e4 a9431fe6 a94427e8 a9452fea a9000662 a9010e64
a9021666 a9032269 a9041e60 a9052a6b a94a7bfd a9494ff4 a94857f6 9102c3ff
d65f03c0 d10103a0 d100c3a1 94003658
WORDS
printf '%b' "$(cat "$dir/octets")" >"$dir/body"
test "$(digest "$dir/body")" = 9eeed8aa970264380295eceec06301c29ba86af4cf58c675e0ce34e359110331
base=4295041856
wrapper=4295053312
panic=4295098624
set -- "$dir/body" "$base" "$wrapper" "$panic"
"$bin" read "$@" >"$dir/calls"
test "$(digest "$dir/calls")" = efdfc85398c95f2cf3605afd5694c59a6917b3b8f1b82d0aa66bdff5296cbc32
"$bin" changes "$@" >"$dir/gap"
test "$(digest "$dir/gap")" = ffdb9904992aec32f23085b558af34d690ff9f55201337d59dda35c55580839e
"$bin" controls "$@" >"$dir/edits"
test "$(digest "$dir/edits")" = c3b01281a86a395e625777cd082a46919df78151caac99d993975eef890dc064
for mode in lift lift-controls; do
    "$bin" "$mode" "$@" "$audit/Timed.lean.in" 144 >"$dir/projection"
    jq -ej '.source' "$dir/projection" >"$dir/$mode"
    jq -e --slurpfile calls "$dir/calls" '.report.calls==$calls[0]' "$dir/projection" >/dev/null
done
test "$(digest "$dir/lift")" = 2031d89654d1cf7a37615935645f967b4b77a48e10849119ac8c8bbc0bca3c2e
test "$(digest "$dir/lift-controls")" = 77747f67ced6d892841ebd714cb06036a7f7a642c1215971a2ffee7e55877ffc
reject 'wrong BL target at 19' read "$dir/body" "$base" "$((wrapper+4))" "$panic"
reject 'wrong BL target at 280' read "$dir/body" "$base" "$wrapper" "$((panic-4))"
reject 'unexpected timing closure extent' read "$dir/calls" "$base" "$wrapper" "$panic"

cat "$dir/body" "$dir/body" "$dir/body" "$dir/body" "$dir/body" "$dir/body" >"$dir/images"
jq -nc --slurpfile calls "$dir/calls" --argjson start "$base" --argjson adapter "$wrapper" \
    --argjson panic "$panic" '[range(6) | {start:$start,adapter:$adapter,panic:$panic,
        surround:"shared",calls:$calls[0],bl:522067228,batch:4295049216}]' >"$dir/info"
template=$audit/ClosureImage.lean.in
"$bin" family "$dir/images" "$dir/info" "$template" >"$dir/proof"
jq -ej '.source' "$dir/proof" >"$dir/ClosureImage.lean"
test "$(digest "$dir/ClosureImage.lean")" = e0995f87eb374d5170f0e8463bbcbe2bbfc3caf52e962cdc1a61ca43b2d46cd3
jq -e --slurpfile edits "$dir/edits" '.controls==$edits[0][1]' "$dir/proof" >/dev/null
jq '.[1].adapter+=4' "$dir/info" >"$dir/bad"
reject 'different caller adapter' family "$dir/images" "$dir/bad" "$template"
sed 's/@FAMILY@/@FAMILY@@FAMILY@/' "$template" >"$dir/duplicate"
reject 'expected placeholder @FAMILY@' family "$dir/images" "$dir/info" "$dir/duplicate"
printf 'x' | dd of="$dir/images" bs=1 seek=1124 conv=notrunc 2>/dev/null
reject 'different caller before assertion BL' family "$dir/images" "$dir/info" "$template"
echo 'Checked 16 timed calls, 8,992 bit changes, the one-row gap and a six-image projection.'

# The original fixed frames are bound by function length and the first SUB.
# The larger split frames and the scalar fallback require exact body pins.
for words in 179 182 187 280 290 299; do
    case "$words" in
        179|280|299) bytes=128; op=ff0302d1 ;;
        *) bytes=112; op=ffc301d1 ;;
    esac
    dd if=/dev/zero of="$dir/frame" bs=4 count="$words" 2>/dev/null
    reject 'unrecognized batch stack frame' frame "$dir/frame"
    printf '%s' "$op" | xxd -r -p | dd of="$dir/frame" conv=notrunc 2>/dev/null
    test "$("$bin" frame "$dir/frame")" = "$bytes"
    test "$("$bin" batch-frame "$dir/frame")" = "$bytes"
    reject 'accepted changed adaptive instruction 1' frame-edits "$dir/frame"
done
dd if=/dev/zero of="$dir/frame" bs=4 count=1083 2>/dev/null
reject 'unrecognized batch stack frame' frame "$dir/frame"
reject 'different grouped fallback' grouped-frame "$dir/frame" "$dir/frame" 4096 8192
echo 'Checked six fixed batch frames and refusal of unpinned split and fallback inputs.'
