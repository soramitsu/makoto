#!/bin/sh
# Exercise each local library through the same locked build pipeline. Never
# publish a lock or executable into a library. Failure is a coverage result
# and causes a nonzero exit after all requested libraries have been checked.
set -eu
export LC_ALL=C
bin=${BIN:-target/selfhost}
if [ "$#" = 0 ]; then
    for file in libraries/*/Kamotsu.toml std/*/Kamotsu.toml; do
        if [ -f "$file" ]; then set -- "$@" "${file%/*}"; fi
    done
fi
if [ "$#" = 0 ] || [ ! -x "$bin/makoto-package" ] || [ ! -x "$bin/makoto-checked" ]; then
    echo 'Build the bootstrap tools and specify at least one package directory.' >&2
    exit 2
fi
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-libraries.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
# The seed emits platform TLS bindings only for packages which call
# them. Keep OpenSSL out of the compiler and other native programs.
link_program() {
    if grep -q '^#include <openssl/ssl.h>$' "$1"; then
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
    "$bin/makoto-package" lock "$1" > "$work/lock" || return 1
    stage=resolve
    "$bin/makoto-package" locked "$1" "$work/lock" > "$work/stream" || return 1
    stage=compile
    "$bin/makoto-package" build-locked "$1" "$work/lock" > "$work/library.c" || return 1
    stage='link'
    link_program "$work/library.c" -o "$work/library" || return 1
    stage=checked
    "$bin/makoto-checked" < "$work/stream" > "$work/checked.c" || return 1
    stage=checked-link
    link_program "$work/checked.c" -o "$work/checked" || return 1
}
failed=0
printf 'package\tresult\tdetail\n'
for pkg do
    if probe "$pkg" 2> "$work/diagnostics"; then
        printf '%s\tbuilt\t%s\n' "$pkg" "$(cat "$work/lock")"
    else
        failed=$((failed + 1))
        if [ ! -s "$work/diagnostics" ]; then echo 'no diagnostic' > "$work/diagnostics"; fi
        printf '%s\t%s\t%s\n' "$pkg" "$stage" "$(head -n 1 "$work/diagnostics" | tr '\t\r' '  ' | cut -c1-180)"
    fi
done
printf '%d/%d libraries built in both modes\n' "$(($# - failed))" "$#" >&2
[ "$failed" -eq 0 ]
