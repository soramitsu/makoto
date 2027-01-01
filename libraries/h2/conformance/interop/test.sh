#!/bin/sh
# Run the h2 library against curl and Node's http2 module on 127.0.0.1.
#   sh test.sh
# BIN selects the Makoto tools, and CURL, NODE and OPENSSL the other programs.
# SANITIZE=1 adds the C sanitizers.
set -eu
if [ "$#" -ne 0 ]; then
    echo "usage: $0" >&2
    exit 2
fi
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
bin=${BIN:-"$here/../../../../target/toolchain"}
curl=${CURL:-curl}
node=${NODE:-node}
openssl=${OPENSSL:-openssl}
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-h2.XXXXXXXX")
pid=
trap '[ -z "$pid" ] || kill "$pid" 2>/dev/null || :; rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM

# The library's contracts are checked.
"$bin/makoto-package" build-checked "$here" > "$work/interop.c"
set -- -std=c11 -O1 -Werror=return-type
if [ "${SANITIZE:-0}" = 1 ]; then
    set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
fi
# shellcheck disable=SC2046
"${CC:-cc}" "$@" "$work/interop.c" $(pkg-config --cflags --libs openssl) -o "$work/interop"

# Wait for the first line of a file from the program in the background.
first_line() {
    until [ -s "$1" ]; do
        kill -0 "$pid"
        sleep 1
    done
}

# Print the report. All of the checks must have run and passed.
counted() { # CHECKS
    cat "$work/report"
    passed=$(awk '{ sum += $2 } END { print sum + 0 }' "$work/report")
    if [ "$result" -ne 0 ] || [ "$passed" -ne "$1" ]; then
        echo "$passed of $1 checks passed, status $result" >&2
        exit 1
    fi
}

# Four requests on one connection, so that curl refers to its table entries.
{
    echo 'x-niue-trace: 4bf92f3577b34da6a3ce929d0e0e4736'
    echo 'authorization: Bearer test-only-token'
    awk 'BEGIN { printf "x-long: "; for (i = 0; i < 300; i++) printf "abcdefghij"; print "" }'
    echo 'accept-encoding: gzip, deflate'
} > "$work/fields"
awk 'BEGIN { for (i = 0; i < 5000; i++) printf "x" }' > "$work/body"
"$curl" --version | head -n 1
"$work/interop" curl "$work/ready" "$work/fields" > "$work/report" &
pid=$!
first_line "$work/ready"
base="http://127.0.0.1:$(cat "$work/ready")"
sent=0
"$curl" --http2-prior-knowledge -sS --max-time 60 -H "@$work/fields" --data-binary "@$work/body" \
    -o "$work/1" -o "$work/2" -o "$work/3" -o "$work/4" "$base/a" "$base/b/c?d=e" "$base/f" "$base/a" || sent=$?
result=0
wait "$pid" || result=$?
pid=
if [ "$sent" -ne 0 ]; then
    echo "curl ended with status $sent" >&2
    result=1
fi
counted 27

run_node() { # CHECKS LOG [DIRECTORY]
    checks=$1
    log=$2
    shift 2
    "$node" "$here/node_server.js" "$@" > "$log" 2> "$work/node-errors" &
    pid=$!
    first_line "$log"
    port=$(sed -n '1s/^{"port":\([0-9]*\)}$/\1/p' "$log")
    if [ "$#" -gt 0 ]; then set -- "$1/ca.pem" "$1/client.pem" "$1/client.key"; fi
    result=0
    "$work/interop" node "$port" "$log" "$@" > "$work/report" || result=$?
    kill "$pid"
    wait "$pid" 2>/dev/null || :
    pid=
    cat "$work/node-errors"
    counted "$checks"
}
echo "Node $("$node" --version), nghttp2 $("$node" -p process.versions.nghttp2), without TLS"
run_node 65 "$work/plain-log"

# Throwaway keys for one run.
certificate() { # NAME SUBJECT EXTENSIONS
    "$openssl" req -newkey ec -pkeyopt ec_paramgen_curve:P-256 -nodes -keyout "$1.key" -out "$1.csr" -subj "/CN=$2" 2>/dev/null
    printf '%b' "$3" > "$1.ext"
    "$openssl" x509 -req -in "$1.csr" -CA ca.pem -CAkey ca.key -CAcreateserial -out "$1.pem" -days 1 -extfile "$1.ext" 2>/dev/null
}
mkdir "$work/certificates"
(
    cd "$work/certificates"
    "$openssl" req -x509 -newkey ec -pkeyopt ec_paramgen_curve:P-256 -nodes -keyout ca.key -out ca.pem -days 1 \
        -subj /CN=h2-interop-test-ca 2>/dev/null
    certificate server localhost 'subjectAltName=DNS:localhost,IP:127.0.0.1\nextendedKeyUsage=serverAuth\n'
    certificate client h2-interop-test-client 'extendedKeyUsage=clientAuth\n'
)
echo "The same over TLS 1.3 with a client certificate"
run_node 67 "$work/tls-log" "$work/certificates"
