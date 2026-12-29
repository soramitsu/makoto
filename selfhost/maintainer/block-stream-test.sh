#!/bin/sh
# Frame the original client and the complete modules it references.
# The package lock for all of Iroha is checked separately and includes
# additional unreferenced modules which this test does not translate.
set -eu
regular=${1:?supply the regular compiler}
checked=${2:?supply the checked compiler}
package=${3:?supply the package tool}
libraries=${4:?supply the ports libraries directory}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-block-stream.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
client="$libraries/iroha/conformance/block_stream"
"$package" lock "$client" > "$tmp/full.lock"
"$package" source "$client" > "$tmp/full.source"
"$package" locked "$client" "$tmp/full.lock" > "$tmp/full.locked"
cmp "$tmp/full.source" "$tmp/full.locked"
[ "$(grep -c '^#file ' "$tmp/full.locked")" -eq 140 ]
[ "$(grep -c '^#spec ' "$tmp/full.locked")" -eq 140 ]
[ "$(grep -c '^#proof ' "$tmp/full.locked")" -eq 20 ]
set -- iroha/src/torii_http norito/src/frame norito/src/payload httparse/src/httparse \
    http/src/http_field http/src/http_status itoa/src/itoa tungstenite/src/websocket \
    base64/src/base64 getrandom/src/getrandom simdutf8/src/simdutf8 sha1/src/sha1
{
    for m do printf 'mod %s;\n' "${m##*/}"; done
    cat "$client/src/main.mkt"
    for m do
        printf '\n#file %s\n' "${m##*/}"
        cat "$libraries/$m.mkt"
    done
    for m do
        printf '\n#spec %s\n' "${m##*/}"
        cat "$libraries/$m.spec.mkt"
        if [ -f "$libraries/$m.proof.mkt" ]; then
            printf '\n#proof %s\n' "${m##*/}"
            cat "$libraries/$m.proof.mkt"
        fi
    done
} > "$tmp/modules"
[ "$(grep -c '^#proof ' "$tmp/modules")" -eq 4 ]
[ "$(grep -c '^#\[test\]' "$tmp/modules")" -eq 39 ]
[ "$(grep -c '^example ' "$tmp/modules")" -eq 182 ]
link() {
    set -- -std=c11 -pthread -Werror=return-type "$@"
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    if [ -n "${OPENSSL_PREFIX:-}" ]; then
        "${CC:-cc}" "$@" -I"$OPENSSL_PREFIX/include" "$tmp/client.c" -L"$OPENSSL_PREFIX/lib" -lssl -lcrypto -o "$tmp/probe"
    else
        # shellcheck disable=SC2046
        "${CC:-cc}" "$@" "$tmp/client.c" $(pkg-config --cflags --libs openssl) -o "$tmp/probe"
    fi
}
refusal() {
    rc=0
    "$tmp/probe" "$@" </dev/null > "$tmp/out" || rc=$?
    [ "$rc" -eq 2 ]
    [ ! -s "$tmp/out" ]
}
for tool in "$regular" "$checked"; do
    "$tool" < "$tmp/modules" > "$tmp/client.c"
    [ "$(grep -c '^f_[0-9][0-9]*_.*();$' "$tmp/client.c")" -eq 39 ]
    if [ "$tool" = "$checked" ]; then
        [ "$(grep -c '^m_bool admitted=1;' "$tmp/client.c")" -eq 182 ]
    fi
    link -DMAKOTO_TEST
    "$tmp/probe"
    link
    # Empty headers, zero height and malformed input are refused
    # by the original module before attempting a connection.
    printf '4\n0\n0\n' > "$tmp/expected"
    "$tmp/probe" invalid 0 </dev/null > "$tmp/out"
    cmp "$tmp/expected" "$tmp/out"
    "$tmp/probe" invalid 1 </dev/null > "$tmp/out"
    cmp "$tmp/expected" "$tmp/out"
    refusal
    refusal invalid bad
    refusal invalid 18446744073709551616
    refusal invalid 1 unused x
done
echo "Iroha block_stream passed 12 original modules, 39 tests, 182 proposals and offline input cases."

