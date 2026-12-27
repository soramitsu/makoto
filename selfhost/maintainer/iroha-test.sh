#!/bin/sh
# Retain every linked test and check the complete example inventory.
# Iroha tests have no peer. Deny networking to the executable on macOS.
set -eu
regular=$1
checked=$2
package=$3
root=$4/iroha
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-iroha.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { echo "Iroha package failed ($1)" >&2; exit 1; }
"$package" freeze "$root" "$tmp/pin"
"$package" locked "$root" "$tmp/pin" > "$tmp/source"
[ "$(grep -c '^#file ' "$tmp/source")" -eq 86 ] || fail modules
[ "$(grep -c '^#spec ' "$tmp/source")" -eq 86 ] || fail companions
[ "$(grep -c '^#\[test\]' "$tmp/source")" -eq 220 ] || fail tests
link() {
    prefix=${OPENSSL_PREFIX:-}
    if [ -z "$prefix" ] && command -v pkg-config >/dev/null 2>&1; then
        prefix=$(pkg-config --variable=prefix openssl 2>/dev/null || :)
    fi
    if [ -n "$prefix" ]; then set -- "-I$prefix/include" "-L$prefix/lib"; fi
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" -std=c11 -pthread -DMAKOTO_TEST -Werror=return-type "$@" \
        "$tmp/program.c" -lssl -lcrypto -o "$tmp/program"
}
for compiler in "$regular" "$checked"; do
    "$compiler" < "$tmp/source" > "$tmp/program.c"
    [ "$(grep -c '^f_[0-9][0-9]*_.*();' "$tmp/program.c")" -eq 220 ] || fail 'test entries'
    link
    if command -v sandbox-exec >/dev/null 2>&1; then
        sandbox-exec -p '(version 1) (allow default) (deny network*)' "$tmp/program"
    else
        "$tmp/program"
    fi
done
[ "$(grep -c '^m_bool admitted=1;' "$tmp/program.c")" -eq 182 ] || fail 'checked examples'
echo 'Locked Iroha passed 86 modules, 220 tests and 182 checked examples.'
