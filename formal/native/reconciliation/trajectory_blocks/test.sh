#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" -eq 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    bin=$work/target/debug/trajectory_blocks
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$work"
refuse() {
    rc=0
    "$bin" "$@" > partial 2> log || rc=$?
    test "$rc" = 1
    test ! -s partial
    test -s log
}

# A boot prefix covering every reached instruction. ADD X0,X0,#1 gives
# a simple kernel-checkable program, including both factored blocks.
base=$((5416+0x3c000))
first=$((base+0x89d0))
last=$((base+0xaa08+16*4))
dd if=/dev/zero of=boot bs=1 count=0 seek=$first 2>/dev/null
pos=$first
while [ "$pos" -lt "$last" ]; do
    printf '\000\004\000\221'
    pos=$((pos+4))
done >> boot
"$bin" blocks boot > modules
test "$(shasum -a 256 modules | cut -d' ' -f1)" = eb7f86a6b12b95d6a0f13688700bea64e2299cd27372cb0e4cedf1ec6fef984f

# Write instruction words in little-endian order. The reference hashes
# cover all eight modules, their order and the name/LF/source/NUL framing.
insert() {
    offset=$((base+$1))
    shift
    for word in "$@"; do
        octal=$(printf '\\0%03o\\0%03o\\0%03o\\0%03o' \
            "$((word & 255))" "$(((word >> 8) & 255))" \
            "$(((word >> 16) & 255))" "$(((word >> 24) & 255))")
        printf '%b' "$octal"
    done | dd of=boot bs=1 seek=$offset conv=notrunc 2>/dev/null
}
insert 0x89d0 0x91000400 0x94000001 0xd65f03c0 0x54ffffe1 0x97ffffff \
    0x37ffffe2 0x35000041 0xb4ffffe2 0xd10003ff 0xfa400800 0xaa200000 \
    0xb1000421 0xba020020 0x7220fc21 0x9a813400
insert 0x8b98 0x2e601c00 0x4ee28420 0x2f10a400 0x5ef1b800 0x0f07e7e0 \
    0x4e183c00 0x6e30a800 0x6e201c00 0x6ea01000 0x4ee08c00 0x6ee03400
insert 0xa24c 0xad3f87e0 0xad7f87e0 0xa93f07e0 0xa97f07e0 0x6cc107e0 \
    0x6dbf07e0 0xf94007e0 0x381ff3e0 0xf8627820 0x38626820
"$bin" blocks boot > modules
test "$(shasum -a 256 modules | cut -d' ' -f1)" = 5216ff2ae90f22add8d516a7cf0adffd57afe929c80c834c186b9981f9b9b0c7

refuse joins boot
refuse blocks modules
head -c "$((last-1))" boot > truncated
refuse blocks truncated
# Fail late on scalar, SIMD, transfer, condition, shift and move encodings.
for word in 0 0x0e000000 0x08000000 0x54000004 0x123f0000 0x72800000; do
    insert 0xaa44 "$word"
    refuse blocks boot
done
echo 'Matched both block programs and refused incomplete and unsupported instructions.'
