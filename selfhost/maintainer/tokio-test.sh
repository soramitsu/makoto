#!/bin/sh
# Execute the complete locked Tokio source closure. The original
# tests use local handles and malformed arguments without networking.
set -eu
regular=$1
checked=$2
package=$3
root=$4/tokio
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-tokio.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { echo "Tokio package failed ($1)" >&2; exit 1; }
"$package" freeze "$root" "$tmp/pin"
"$package" locked "$root" "$tmp/pin" > "$tmp/source"
[ "$(grep -c '^#file ' "$tmp/source")" -eq 9 ] || fail sources
[ "$(grep -c '^#spec ' "$tmp/source")" -eq 9 ] || fail companions
[ "$(grep -c '^example ' "$tmp/source")" -eq 185 ] || fail proposals
[ "$(grep -c '^#\[test\]' "$tmp/source")" -eq 11 ] || fail tests
link() {
    set -- -std=c11 -pthread -Werror=return-type -DMAKOTO_TEST
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    if [ -n "${OPENSSL_PREFIX:-}" ]; then
        "${CC:-cc}" "$@" -I"$OPENSSL_PREFIX/include" "$tmp/package.c" -L"$OPENSSL_PREFIX/lib" -lssl -lcrypto -o "$tmp/program"
    else
        # shellcheck disable=SC2046
        "${CC:-cc}" "$@" "$tmp/package.c" $(pkg-config --cflags --libs openssl) -o "$tmp/program"
    fi
}
for tool in "$regular" "$checked"; do
    "$tool" < "$tmp/source" > "$tmp/package.c" || fail compile
    awk '/^#\[test\]/{ getline; sub(/\(.*/,"",$2);print $2 }' "$tmp/source" > "$tmp/names"
    while read -r name; do
        grep -Eq "^f_[0-9]+_$name\\(\\);" "$tmp/package.c" || fail "$name"
    done < "$tmp/names"
    link
    out=$("$tmp/program") || fail execution
    [ "$out" = 'truetruetruetruefalsefalsefalse
210020011220
1
2
6
3
1
6 5
2
3
3
1
5
7
0
4
1
111
10
2
10
2' ] || fail "output $out"
done
[ "$(grep -c '^m_bool admitted=1;' "$tmp/package.c")" -eq 185 ] || fail coverage
echo 'Locked Tokio passed 9 modules, 11 tests and 185 checked examples.'
