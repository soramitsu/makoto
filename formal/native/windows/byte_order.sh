#!/bin/sh
# Windows uses the checked snapshot because the bootstrap runtime needs POSIX.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-byte-order.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM

if [ "${1:-}" = --windows ]; then
    case "${2:-}" in x86_64|aarch64) ;; *) echo "Expected x86_64 or aarch64" >&2; exit 2 ;; esac
    cc=${MAKOTO_TEST_CLANG:-'C:/Program Files/LLVM/bin/clang.exe'}
    case "$cc" in /*|[A-Za-z]:[\\/]*) ;; *) echo "Expected an absolute Clang path" >&2; exit 2 ;; esac
    cp "$here/byte_order.inc" "$tmp/"
    set -- "--target=$2-pc-windows-msvc" -fuse-ld=lld
else
    cc=${CC:-clang}
    seed=${SEED:-"$here/../../../target/toolchain/makoto-seed"}
    "$seed" < "$here/byte_order.mkt" > "$tmp/full.c"
    # Keep the emitted probe and main, and only the portable runtime helpers
    # they call. Replace the single call to the identity stub with the shim.
    awk '
        BEGIN { print "/* Generated from byte_order.mkt by byte_order.sh --emit. */" }
        /^typedef (_Bool m_bool;|uint64_t m_u64,|uint16_t m_u16;)/ ||
        /^typedef struct .* m_slice;$/ || /^#define LIT\(/ ||
        /^static void (check|f_print_bytes|f_print_str|f_print_uint|f_println)\(/ ||
        /^static m_u64 (shl|shr|add)\(/ {print}
        /^m_u64 f_[0-9]+_probe\(.*\) \{$/ {body=1}
        /^int main\(/ {body=0}
        body {calls += gsub(/f_[0-9]+_reverse\(/, "reverse("); print}
        END {if (body || calls != 1) exit 1}
    ' "$tmp/full.c" > "$tmp/byte_order.inc"
    if [ "${1:-}" = --emit ]; then cat "$tmp/byte_order.inc"; exit 0; fi
    if [ "$#" != 0 ]; then echo "Expected --emit or --windows ARCH" >&2; exit 2; fi
    cmp "$tmp/byte_order.inc" "$here/byte_order.inc"
    # The same Makoto control must reject the identity instruction.
    "$cc" -std=c11 -O2 -Werror=return-type "$tmp/full.c" -o "$tmp/unbound"
    code=0
    "$tmp/unbound" > "$tmp/rejected" 2>&1 || code=$?
    test "$code" = 101
    grep -q 'byte order mismatch for input ' "$tmp/rejected"
fi
"$cc" "$@" -std=c11 -O2 -Wall -Wextra -Werror -I "$tmp" "$here/byte_order.c" -o "$tmp/control.exe"
"$tmp/control.exe"
