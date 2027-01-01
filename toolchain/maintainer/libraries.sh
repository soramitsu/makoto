#!/bin/sh
# Exercise each local library through the same locked build pipeline. Never
# publish a lock or executable into a library. Failure is a coverage result
# and causes a nonzero exit after all requested libraries have been checked.
set -eu
export LC_ALL=C
bin=${BIN:-target/toolchain}
kit=
if [ "${1:-}" = --kit ]; then
    if [ "$#" != 2 ] || [ ! -x "$bin/makoto-seed" ]; then
        echo 'Usage with a built seed: libraries.sh --kit MAKOTO_LIBRARIES_DIRECTORY' >&2
        exit 2
    fi
    kit=$(CDPATH='' cd "$2" && pwd -P)
    # Authenticate both the relative paths and their pins before
    # consuming the inventory. Never create fresh locks in this mode.
    "${LIBRARY_VERIFIER:-$bin/verify-libraries}" "$kit" >&2
    shift 2
fi
if [ "$#" = 0 ] && [ -z "$kit" ]; then
    for file in libraries/*/Kamotsu.toml std/*/Kamotsu.toml; do
        if [ -f "$file" ]; then set -- "$@" "${file%/*}"; fi
    done
fi
if { [ "$#" = 0 ] && [ -z "$kit" ]; } || [ ! -x "$bin/makoto-package" ] || [ ! -x "$bin/makoto-checked" ]; then
    echo 'Build the bootstrap tools and specify at least one package directory.' >&2
    exit 2
fi
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-libraries.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
# Only link platform libraries requested by the emitted translation.
# BLS uses the same staged static archives as the production host.
link_program() {
    if grep -q '^#include <blst.h>$' "$1"; then
        if [ -z "${MAKOTO_BLST_PREFIX:-}" ] || [ -z "${OPENSSL_PREFIX:-}" ]; then
            echo 'BLS requires MAKOTO_BLST_PREFIX and OPENSSL_PREFIX (Kotowari 01).' >&2
            return 1
        fi
        set -- "$@" "-I$MAKOTO_BLST_PREFIX/include" "-I$OPENSSL_PREFIX/include" \
            "$MAKOTO_BLST_PREFIX/lib/libblst.a"
        if grep -q '^#include <openssl/ssl.h>$' "$1"; then
            set -- "$@" "$OPENSSL_PREFIX/lib/libssl.a"
        fi
        set -- "$@" "$OPENSSL_PREFIX/lib/libcrypto.a"
    elif grep -q '^#include <openssl/ssl.h>$' "$1"; then
        prefix=${OPENSSL_PREFIX:-}
        if [ -z "$prefix" ] && command -v pkg-config >/dev/null 2>&1; then
            prefix=$(pkg-config --variable=prefix openssl 2>/dev/null || :)
        fi
        if [ -n "$prefix" ]; then
            set -- "$@" "-I$prefix/include" "-L$prefix/lib"
        fi
        set -- "$@" -lssl -lcrypto
    fi
    "${CC:-cc}" -std=c11 -Werror=return-type -pthread "$@"
}
probe() {
    stage=lock
    if [ "$#" = 2 ]; then
        cp "$2" "$work/lock" || return 1
    else
        "$bin/makoto-package" lock "$1" > "$work/lock" || return 1
    fi
    stage=resolve
    "$bin/makoto-package" locked "$1" "$work/lock" > "$work/stream" || return 1
    stage=compile
    if [ "$#" = 2 ]; then
        "$bin/makoto-seed" < "$work/stream" > "$work/library.c" || return 1
    else
        "$bin/makoto-package" build-locked "$1" "$work/lock" > "$work/library.c" || return 1
    fi
    stage='link'
    link_program "$work/library.c" -o "$work/library" || return 1
    stage=checked
    "$bin/makoto-checked" < "$work/stream" > "$work/checked.c" || return 1
    stage=checked-link
    link_program "$work/checked.c" -o "$work/checked" || return 1
}
failed=0
total=0
printf 'package\tresult\tdetail\n'
report() {
    total=$((total + 1))
    if probe "$@" 2> "$work/diagnostics"; then
        printf '%s\tbuilt\t%s\n' "$1" "$(cat "$work/lock")"
    else
        failed=$((failed + 1))
        if [ ! -s "$work/diagnostics" ]; then echo 'no diagnostic' > "$work/diagnostics"; fi
        printf '%s\t%s\t%s\n' "$1" "$stage" "$(head -n 1 "$work/diagnostics" | tr '\t\r' '  ' | cut -c1-180)"
    fi
}
if [ -n "$kit" ]; then
    while IFS="$(printf '\t')" read -r dir lock; do
        report "$kit/$dir" "$kit/$lock" < /dev/null
    done < "$kit/roots.tsv"
else
    for pkg do report "$pkg"; done
fi
printf '%d/%d libraries built in both modes\n' "$((total - failed))" "$total" >&2
[ "$total" -gt 0 ] && [ "$failed" -eq 0 ]
