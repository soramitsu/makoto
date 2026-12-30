#!/bin/sh
# Compile the complete WebSocket graph twice, with a separate source
# lock for the Base64 API and the repository's rand capability patch.
# A current catalog already provides both and needs no modifications.
set -eu
regular=$1
checked=$2
package=$3
catalog=$4
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
patches=${5:-"$here/../../libraries/patches"}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-websocket.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { echo "WebSocket package failed ($1)" >&2; exit 1; }

for dir in websocket sha1 base64 getrandom http1 tokio; do
    [ ! -L "$catalog/$dir" ] || fail "link $dir"
    cp -R "$catalog/$dir" "$tmp/"
done
"$package" freeze "$tmp/websocket" "$tmp/original"
case "${6:-export}" in
current)
    [ "$(cat "$tmp/original")" = 'makoto-seed/1 sha256:a7517f54ce178d079e3172f378ad3cf407604cef11f97edde8ef0f3b14b0a1ed' ] || fail current
    expected=495
    label=current
    "$package" locked "$tmp/websocket" "$tmp/original" > "$tmp/source"
    ;;
export)
[ "$(cat "$tmp/original")" = 'makoto-seed/1 sha256:684cf428b9e85e0146325723c559598f7ac3e60bac296c11e6c963733e138e7f' ] || fail original
# Leave the original decoder intact for comparison. Reuse its release
# specification of valid strings, unused tail bits and decoded size.
cp -R "$tmp/base64" "$tmp/proofs"
patch -s -F0 -d "$tmp/proofs" -p1 < "$patches/base64-54fdc967-proofs.patch"
patch -s -F0 -d "$tmp/getrandom" -p1 < "$patches/getrandom-9ad28eac-services.patch"
sed -n '/^spec fn code(/,/^pub spec fn decoded_byte(/ { /^pub spec fn decoded_byte(/!p; }' \
    "$tmp/proofs/src/base64.spec.mkt" >> "$tmp/base64/src/base64.spec.mkt"
for suffix in mkt spec.mkt; do
    cat "$here/websocket/length.$suffix" >> "$tmp/base64/src/base64.$suffix"
done
"$package" freeze "$tmp/websocket" "$tmp/compat"
[ "$(cat "$tmp/compat")" = 'makoto-seed/1 sha256:1df2b5a72455ab9c6fa4032f8a6d2d2d35fe2dd45419372056b8348dbf44bf41' ] || fail compatibility
"$package" locked "$tmp/websocket" "$tmp/compat" > "$tmp/source"
expected=481
label=compatibility
;;
*) fail catalog ;;
esac
[ "$(grep -c '^#file ' "$tmp/source")" -eq 28 ] || fail modules
[ "$(grep -c '^#spec ' "$tmp/source")" -eq 28 ] || fail companions
[ "$(grep -c '^example ' "$tmp/source")" -eq "$expected" ] || fail proposals
[ "$(grep -c '^example .*Io::Gone' "$tmp/source")" -eq 23 ] || fail vacant
awk '/^#\[test\]/{ getline; sub(/\(.*/,"",$2);print $2 }' "$tmp/source" > "$tmp/names"
[ "$(wc -l < "$tmp/names")" -eq 27 ] || fail tests
link() {
    set -- -std=c11 -pthread -Werror=return-type -Werror=incompatible-pointer-types -DMAKOTO_TEST "$tmp/package.c"
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    if [ -n "${OPENSSL_PREFIX:-}" ]; then
        "${CC:-cc}" "$@" -I"$OPENSSL_PREFIX/include" -L"$OPENSSL_PREFIX/lib" -lssl -lcrypto -o "$tmp/program"
    else
        # shellcheck disable=SC2046
        "${CC:-cc}" "$@" $(pkg-config --cflags --libs openssl) -o "$tmp/program"
    fi
}
# Build the full release patch separately too. Its output predicates
# match the optional result inside a quantified byte comparison.
if [ "$label" = compatibility ]; then
"$package" source "$tmp/proofs" > "$tmp/release"
for tool in "$regular" "$checked"; do
    "$tool" < "$tmp/release" > "$tmp/package.c" || fail "release compile"
    link
    "$tmp/program" < /dev/null || fail "release tests"
done
[ "$(grep -c '^m_bool admitted=1;' "$tmp/package.c")" -eq 6 ] || fail "release examples"
fi
for tool in "$regular" "$checked"; do
    "$tool" < "$tmp/source" > "$tmp/package.c" || fail compile
    while read -r name; do
        grep -Eq "^f_[0-9]+_$name\\(\\);" "$tmp/package.c" || fail "$name"
    done < "$tmp/names"
    link
    "$tmp/program" < /dev/null > "$tmp/out"
    [ "$(cat "$tmp/out")" = 'truetruetruetruefalsefalsefalse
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
2' ] || fail output
done
[ "$(grep -c '^m_bool admitted=1;' "$tmp/package.c")" -eq "$expected" ] || fail coverage
echo "WebSocket $label build passed 28 modules, 27 tests and $expected checked examples."
