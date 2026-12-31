#!/bin/sh
# The Makoto driver selects the kernel, implementation and build flags.
set -efu
root=$(CDPATH='' cd "$(dirname "$0")/../.." && pwd)
tests=$root/crates/makoto-cgen/tests
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-kernels.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
arch=
cpu=
run=$tmp/run
if [ "${1:-}" = --windows ]; then
    # The POSIX bootstrap job regenerates and compares both fixtures.
    arch=${2:?expected Windows target architecture}
    case "$arch" in x86_64|aarch64) ;; *) exit 2 ;; esac
    cc=${MAKOTO_TEST_CLANG:-'C:/Program Files/LLVM/bin/clang.exe'}
    case "$cc" in /*|[A-Za-z]:[\\/]*) ;; *) echo "Expected an absolute Clang path" >&2; exit 2 ;; esac
    run=$tmp/run.exe
    cp "$tests/differential/utf8_cases.h" "$tmp/"
    tr -d '\r' < "$tests/differential/kernel_tests.txt" > "$tmp/kernel_tests.txt"
    if [ "$arch" = x86_64 ]; then
        # MSVC lacks the runtime for Clang's dynamic PCLMUL feature check.
        # Probe the executing CPU without enabling unrelated ISA extensions.
        "$cc" --target=x86_64-pc-windows-msvc -march=native -dM -E -x c - </dev/null > "$tmp/features"
        if grep -q '^#define __PCLMUL__ ' "$tmp/features"; then
            cpu=-mpclmul
        else
            cpu='-DMK_CCITT_TEST_PORTABLE=1 -DMK_CRC64_TEST_PORTABLE=1'
            echo "Windows host lacks PCLMUL, using portable CRCs."
        fi
    fi
else
    seed=${1:-"$root/target/toolchain/makoto-seed"}
    cc=${CC:-clang}
    generate() {
        "$seed" < "$tests/$1.mkt" > "$tmp/cases.c"
        "$cc" -std=c11 -O2 -Werror=return-type "$tmp/cases.c" -o "$tmp/cases"
        "$tmp/cases" > "$tmp/$2"
        cmp "$tests/differential/$2" "$tmp/$2"
    }
    generate utf8_kernel utf8_cases.h
    generate kernel_tests kernel_tests.txt
fi

count=0
while read -r kernel mode build flags; do
    case "$kernel" in utf8|crc16|crc64) ;; *) exit 2 ;; esac
    # Split only the generated options, with globbing disabled. Keep all
    # filesystem paths separate so a checkout can contain spaces.
    set -- -std=c11 -Wall -Wextra -Werror -fno-strict-aliasing -I "$tmp" \
        -I "$tests/.." $flags "$tests/differential/${kernel}_kernel.c" -o "$run"
    if [ -n "$arch" ]; then
        set -- "$@" "--target=$arch-pc-windows-msvc" -fuse-ld=lld -D_CRT_SECURE_NO_WARNINGS \
            -include "$tests/support/streams.c"
        if [ "$kernel" != utf8 ] && [ "$mode" = native ]; then set -- "$@" $cpu; fi
    fi
    case "$build" in
        optimized) ;;
        sanitized)
            if [ -n "$arch" ]; then
                # The Windows LLVM distribution has no ASan runtime.
                set -- "$@" -fsanitize=undefined -fsanitize-trap=all
            else
                set -- "$@" -fsanitize=undefined,address -fno-sanitize-recover=all
            fi ;;
        *) exit 2 ;;
    esac
    "$cc" "$@" </dev/null
    UBSAN_OPTIONS=halt_on_error=1 ASAN_OPTIONS=halt_on_error=1 "$run" </dev/null
    echo "$kernel $mode $build passed"
    count=$((count + 1))
done < "$tmp/kernel_tests.txt"
test "$count" = 12
