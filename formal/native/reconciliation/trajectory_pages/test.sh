#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" -eq 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    bin=$work/target/debug/trajectory_pages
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

export LC_ALL=C
sparse() {
    : >"$1"
    dd if=/dev/zero of="$1" bs=1 count=0 seek="$2" 2>/dev/null
}
matches() {
    test "$(shasum -a 256 result | cut -d' ' -f1)" = "$1"
}

# Use the complete schedule with zero state changes. A short trace or
# altered checkpoint must fail without publishing any partial modules.
first=542768
sparse boot 50542768
sparse states $((33*4976))
sparse trace $((20069979*16))
i=0
while [ "$i" -lt 13 ]; do
    n=255
    if [ "$i" = 12 ]; then n=77; fi
    dd if=/dev/zero bs=1 count=$n 2>/dev/null | tr '\000' '\001' |
        dd of=boot bs=1 seek=$((first+65535*i+65280)) conv=notrunc 2>/dev/null
    i=$((i+1))
done
"$bin" pages boot trace states >result
matches 1384d66a7ee7109d8c95168429bbc6a2da072b65e8e06c686e65d137c04c2cc5
printf '\001' | dd of=states bs=1 seek=$((33*4976-1)) conv=notrunc 2>/dev/null
refuse pages boot trace states
sparse states $((33*4976))
sparse trace $((20069979*16-1))
refuse pages boot trace states
sparse trace $((20069979*16+1))
refuse pages boot trace states

# A 63-byte record starts 16 bytes before a refill boundary. It updates
# the stack, final output byte, flags and both halves of a SIMD register.
sparse trace $((2047*16))
{
    printf '\007\000\000\000\000\000\000\000\000\000\000\000\002\002\001\003ab'
    printf '\000\360\377\017\003\000\000\000\027\377\017\000\060\003\000\000\000\143'
    printf '\040\000\000\000\060\000\000\000\000\041\007\000\000\000\000\000\000\000'
    printf '\042\001\000\000\000\000\000\000\000'
} >>trace
"$bin" frame 2048 boot trace >result
matches e6f401a777599e9c7523717a7967d6eb2bc416e4b42c3b5047e7383b9db8f9bc
refuse frame 2047 boot trace
refuse frame 2049 boot trace
for offset in 36 37 21 30; do
    cp trace edit
    printf '\141' | dd of=edit bs=1 seek=$((2047*16+offset)) conv=notrunc 2>/dev/null
    refuse frame 2048 boot edit
done

# Check the last two rows of each column, including byte order.
for offset in 999998 49999998; do
    printf '\000\001' | dd of=boot bs=1 seek=$((first+offset)) conv=notrunc 2>/dev/null
done
for column in 0 1 2 3 4 5; do
    printf '\000\001\002\003\004\005\006\007\010\011\012\013\014\015\016\017' |
        dd of=boot bs=1 seek=$((first+1000000+8000000*column+7999984)) conv=notrunc 2>/dev/null
done
"$bin" window 999998 2 boot >result
matches 9ea0f6b90b3c562e5053ed29076be709b5314fac3846b712a6587d57794324ba
refuse window 999999 2 boot
refuse window 0 257 boot
refuse window 0 1 states
echo 'Matched 505 modules, a split record and eight columns. Rejected altered inputs.'
