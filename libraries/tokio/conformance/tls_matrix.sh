#!/bin/sh
# TLS conformance of tokio's socket module on loopback. The peers are the
# openssl command, curl and the program itself.
#
# usage: tls_matrix.sh TLS PEER CERTIFICATES
#
# TLS and PEER are the programs built from tls/ and peer/, and CERTIFICATES is
# a directory from make_certs.sh. OPENSSL and CURL name the commands.
# LINKED_OPENSSL names the command of the OpenSSL that TLS is linked with.
# VERBOSE=1 shows the output of the cases that pass too.
set -eu
if [ "$#" -ne 3 ]; then
    echo "usage: $0 TLS PEER CERTIFICATES" >&2
    exit 2
fi
tls=$1
peer=$2
certs=$(CDPATH='' cd "$3" && pwd -P)
openssl=${OPENSSL:-openssl}
curl=${CURL:-/usr/bin/curl}
linked=${LINKED_OPENSSL:-$(pkg-config --variable=prefix openssl)/bin/openssl}
unset SSL_CERT_FILE SSL_CERT_DIR
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-tls.XXXXXXXX")
server=
client=
trap '[ -z "$server$client" ] || kill $server $client 2>/dev/null || :; rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
cases=0
passed=0
omitted=0
echo hello > "$work/hello"

# Wait for a program and leave its exit status in status. A program that is
# still running after SECONDS is killed.
finish() { # PID SECONDS
    tries=0
    while kill -0 "$1" 2>/dev/null; do
        if [ "$tries" -ge "$(($2 * 10))" ]; then
            echo "[killed after $2 seconds]" >> "$work/server"
            kill -9 "$1"
            break
        fi
        sleep 0.1
        tries=$((tries + 1))
    done
    status=0
    wait "$1" 2>/dev/null || status=$?
}

# macOS can leave the TCP sockets out of netstat's list, depending on the program
# that started this script. lsof finds them then.
listens() {
    netstat -an | grep -Eq "127\.0\.0\.1[.:]$port .*LISTEN" ||
        lsof -nP -iTCP:"$port" -sTCP:LISTEN > /dev/null 2>&1
}

listening() {
    looks=0
    until listens; do
        looks=$((looks + 1))
        if [ "$looks" -gt 600 ] || ! kill -0 "$server" 2>/dev/null; then
            cat "$work/server" >&2
            echo "$0: the server did not start" >&2
            exit 1
        fi
        sleep 0.1
    done
}

begin() {
    port=$("$peer" port)
    ok=1
    : > "$work/server"
}

makoto_server() { # CA|- PROTOCOLS
    begin
    ca=$1
    if [ "$ca" != - ]; then ca=$certs/$ca; fi
    "$tls" server "$port" "$certs/server.pem" "$certs/server.key" "$ca" "$2" 1 > "$work/server" 2>&1 &
    server=$!
    listening
}

# openssl s_server answers one connection with each line reversed.
s_server() { # CERTIFICATE [OPTION...]
    begin
    cert=$1
    shift
    "$openssl" s_server -accept "127.0.0.1:$port" -cert "$certs/$cert.pem" -key "$certs/$cert.key" \
        -tls1_3 -rev -naccept 1 "$@" > "$work/server" 2>&1 &
    server=$!
    listening
}

# Run one client to its end, then wait for the server.
run() { # COMMAND...
    "$@" < "$work/hello" > "$work/client" 2>&1 &
    client=$!
    finish "$client" 30
    client=
    code=$status
    finish "$server" 30
    server=
}

makoto() { # client|rawclient NAME ROOTS IDENTITY|-
    roots=$3
    if [ "$roots" != - ]; then roots=$certs/$roots; fi
    if [ "$4" = - ]; then
        run "$tls" "$1" 127.0.0.1 "$2" "$port" "$roots" - - h2 1
    else
        run "$tls" "$1" 127.0.0.1 "$2" "$port" "$roots" "$certs/$4.pem" "$certs/$4.key" h2 1
    fi
}

s_client() { # OPTION...
    run "$openssl" s_client -connect "127.0.0.1:$port" -servername localhost -CAfile "$certs/ca.pem" -tls1_3 -quiet "$@"
}

accepted() { if [ "$code" -ne 0 ]; then ok=0; fi; }
refused() { if [ "$code" -eq 0 ]; then ok=0; fi; }
client_says() { grep -Fq -- "$1" "$work/client" || ok=0; }
client_error() { grep -Eq "^handshake error $1" "$work/client" || ok=0; }
client_lacks() { if grep -Fq -- "$1" "$work/client"; then ok=0; fi; }
server_says() { grep -Fq -- "$1" "$work/server" || ok=0; }
server_lacks() { if grep -Fq -- "$1" "$work/server"; then ok=0; fi; }

verdict() { # CASE
    cases=$((cases + 1))
    if [ "$ok" -eq 1 ]; then
        passed=$((passed + 1))
        echo "PASS $1"
        if [ "${VERBOSE:-0}" != 1 ]; then return; fi
    else
        echo "FAIL $1"
    fi
    echo "    client exit status $code"
    sed 's/^/    client | /' "$work/client"
    sed 's/^/    server | /' "$work/server"
}

echo "openssl: $("$openssl" version)"
echo "openssl linked by the program: $("$linked" version)"
echo "curl: $("$curl" -V | sed -n 1p)"
: > "$certs/empty.pem"

for name in localhost 127.0.0.1; do
    s_server server -CAfile "$certs/ca.pem" -Verify 1 -verify_return_error -alpn h2
    makoto client "$name" ca.pem client
    accepted
    client_says 'alpn h2'
    client_says 'reply gnip'
    verdict "makoto client (verify $name) -> s_server -Verify 1 -tls1_3 -alpn h2"
done

makoto_server ca.pem h2
s_client -cert "$certs/client.pem" -key "$certs/client.key" -alpn h2 -verify_return_error
client_says hello
server_says 'conn handshake ok alpn h2'
server_says 'server served 1 failed 0'
verdict 's_client -tls1_3 -alpn h2 (client cert) -> makoto server requiring client certs'

# The curl of macOS refuses the option --tlsv1.3 but negotiates TLS 1.3. Its
# LibreSSL 3.3.6 cannot read the request for a client certificate that OpenSSL 4
# sends, so try the server of the linked OpenSSL first.
curl_with_certificate() {
    run "$curl" -v -sS --http1.1 --cacert "$certs/ca.pem" --cert "$certs/client.pem" --key "$certs/client.key" \
        --resolve "localhost:$port:127.0.0.1" "https://localhost:$port/"
}
words='curl --http1.1 (client cert, TLS 1.3 negotiated) -> makoto server'
begin
"$linked" s_server -accept "127.0.0.1:$port" -cert "$certs/server.pem" -key "$certs/server.key" -tls1_3 -www \
    -naccept 1 -CAfile "$certs/ca.pem" -Verify 1 -verify_return_error > "$work/server" 2>&1 &
server=$!
listening
curl_with_certificate
if [ "$code" -eq 0 ]; then
    makoto_server ca.pem both
    curl_with_certificate
    accepted
    grep -qx hello "$work/client" || ok=0
    client_says 'SSL connection using TLSv1.3'
    server_says 'alpn http/1.1'
    verdict "$words"
else
    echo "NOT RUN $words: curl refuses $("$linked" version | cut -d ' ' -f 1,2) itself"
    cases=$((cases + 1))
    omitted=1
fi

makoto_server ca.pem h2
makoto client localhost ca.pem client
accepted
client_says 'reply ping'
client_says 'alpn h2'
server_lacks 'peer_certificate_bytes 0'
verdict 'makoto client -> makoto server, mutual TLS, ALPN h2'

s_server server -CAfile "$certs/ca.pem" -Verify 1 -verify_return_error -alpn h2
makoto client localhost other-ca.pem client
refused
client_lacks reply
verdict 'NEG wrong CA: makoto client trusting another CA -> s_server'

makoto_server ca.pem h2
makoto client localhost other-ca.pem client
refused
client_lacks reply
server_says 'server served 0'
verdict 'NEG wrong CA: makoto client trusting another CA -> makoto server'

s_server server -CAfile "$certs/ca.pem" -Verify 1 -verify_return_error -alpn h2
makoto client localhost ca.pem -
refused
client_lacks reply
verdict 'NEG missing client cert: makoto client without cert -> s_server -Verify 1'

makoto_server ca.pem h2
makoto client localhost ca.pem -
refused
client_lacks reply
server_says 'server served 0'
verdict 'NEG missing client cert: makoto client without cert -> makoto server'

makoto_server ca.pem h2
s_client -alpn h2
client_lacks hello
server_says 'server served 0 failed 1'
verdict 'NEG missing client cert: s_client without cert -> makoto server'

makoto_server ca.pem both
run "$curl" -sS --http1.1 --cacert "$certs/ca.pem" --resolve "localhost:$port:127.0.0.1" "https://localhost:$port/"
refused
client_lacks hello
server_says 'server served 0'
verdict 'NEG missing client cert: curl without cert -> makoto server'

makoto_server ca.pem h2
makoto client localhost ca.pem rogue
refused
client_lacks reply
server_says 'server served 0'
verdict 'NEG client cert from another CA -> makoto server'

s_server server -CAfile "$certs/ca.pem" -Verify 1 -alpn h2
makoto client wrong.test ca.pem client
refused
client_says 'handshake error'
verdict 'NEG wrong host name: verify wrong.test against a localhost/127.0.0.1 certificate'

makoto_server ca.pem h2
makoto client 127.0.0.2 ca.pem client
refused
client_says 'handshake error'
verdict 'NEG wrong IP: verify 127.0.0.2 against a 127.0.0.1 certificate (makoto server)'

s_server server -CAfile "$certs/ca.pem" -Verify 1 -alpn http/1.1
makoto client localhost ca.pem client
refused
client_lacks reply
verdict 'NEG ALPN mismatch: makoto client requiring h2 -> s_server offering http/1.1'

makoto_server ca.pem h2
s_client -cert "$certs/client.pem" -key "$certs/client.key" -alpn http/1.1
client_lacks hello
server_says 'server served 0 failed 1'
verdict 'NEG ALPN mismatch: s_client offering http/1.1 -> makoto server requiring h2'

makoto_server ca.pem http11
makoto client localhost ca.pem client
refused
client_lacks reply
server_says 'server served 0'
verdict 'NEG ALPN mismatch: makoto client h2 -> makoto server http/1.1'

makoto_server ca.pem h2
run "$curl" -sS --http1.1 "http://127.0.0.1:$port/"
client_lacks hello
server_says 'server served 0'
verdict 'NEG plaintext HTTP to the TLS server is refused'

# Review F1: an empty trust input is refused before the handshake. It never
# falls back to the default store, even when SSL_CERT_FILE names the right CA.
empty_roots() { # client|rawclient WORDS
    s_server server -alpn h2
    SSL_CERT_FILE=$certs/ca.pem
    export SSL_CERT_FILE
    makoto "$1" localhost - -
    unset SSL_CERT_FILE
    refused
    client_says 'handshake error kind 4 status -22'
    client_lacks reply
    if [ "$1" = rawclient ]; then client_says 'handle after failure: close -9'; fi
    verdict "NEG $2: no roots, SSL_CERT_FILE=ca.pem, is refused before the handshake"
    s_server server -alpn h2
    makoto "$1" localhost empty.pem -
    refused
    client_says 'handshake error kind 4 status -22'
    client_lacks reply
    if [ "$1" = rawclient ]; then client_says 'handle after failure: close -9'; fi
    verdict "NEG $2: an empty roots file is refused before the handshake"
}

empty_roots client 'F1 makoto client'
makoto_server empty.pem h2
s_client -alpn h2
client_lacks hello
server_says 'conn handshake error kind 4 status -22'
server_says 'server served 0 failed 1'
verdict 'NEG F1 makoto server with an empty CLIENT_CA file refuses (s_client without cert)'

makoto_server - h2
s_client -alpn h2 -verify_return_error
client_says hello
server_says 'conn handshake ok alpn h2 peer_certificate_bytes 0'
server_says 'server served 1 failed 0'
verdict 'tls_server_no_client_auth: s_client without cert -> makoto server'

# Review F2: names as rustls checks them. The runtime makes OpenSSL itself refuse
# a certificate without a SAN and a partial wildcard (status -100). An earlier
# one left them to tls_names, which refuses them after the handshake (status 0).
named() { # CERTIFICATE NAME WORDS [REFUSAL]
    s_server "$1" -alpn h2
    makoto client "$2" ca.pem -
    if [ -z "${4-}" ]; then
        accepted
        client_says reply
        verdict "F2 $3"
    else
        refused
        client_error "$4"
        client_lacks reply
        verdict "NEG F2 $3"
    fi
}

named cnonly localhost 'CN=localhost and no SAN, verify localhost' 'kind 3 status (0|-100)$'
named partial foo.example.test 'partial wildcard f*.example.test, verify foo.example.test' 'kind 3 status (0|-100)$'
named wild a.example.test 'wildcard *.example.test, verify a.example.test'
named wild A.Example.TEST 'wildcard *.example.test, verify A.Example.TEST'
named wild a.b.example.test 'wildcard *.example.test, verify a.b.example.test' 'kind 3'
named wild example.test 'wildcard *.example.test, verify example.test' 'kind 3'
named server LOCALHOST 'SAN localhost, verify LOCALHOST'
named server 127.1 'invalid host 127.1 (neither an address nor a DNS name)' 'kind 4 status -22'
named server local_host- 'invalid host local_host- (label ends with -)' 'kind 4 status -22'

# socket::tls_client_handle, the form of tls_client for a raw handle. Closing
# the handle again gives -9 when the failed upgrade had closed it.
s_server server -CAfile "$certs/ca.pem" -Verify 1 -verify_return_error -alpn h2
makoto rawclient localhost ca.pem client
accepted
client_says 'raw handle returned unchanged'
client_says 'alpn h2'
client_says 'reply gnip'
verdict 'raw handle: good leaf (s_server -Verify 1 -alpn h2), handle returned unchanged'

empty_roots rawclient 'raw handle'

raw_refusal() { # CERTIFICATE NAME WORDS REFUSAL [OPTION...]
    cert=$1
    name=$2
    words=$3
    refusal=$4
    shift 4
    s_server "$cert" "$@"
    makoto rawclient "$name" ca.pem -
    refused
    client_error "$refusal"
    client_says 'handle after failure: close -9'
    client_lacks reply
    verdict "NEG raw handle: $words"
}

raw_refusal cnonly localhost 'CN=localhost and no SAN, verify localhost' 'kind 3 status (0|-100)$' -alpn h2
raw_refusal partial foo.example.test 'partial wildcard f*.example.test, verify foo.example.test' 'kind 3 status (0|-100)$' -alpn h2
raw_refusal server wrong.test 'wrong host: verify wrong.test against localhost/127.0.0.1' 'kind 3 status -' -alpn h2
raw_refusal server 127.1 'invalid host 127.1' 'kind 4 status -22' -alpn h2
raw_refusal server localhost 'ALPN h2 required, s_server without ALPN selects none (refused after the handshake)' \
    'kind 5 status 0'

makoto_server ca.pem h2
makoto rawclient localhost ca.pem client
accepted
client_says 'reply ping'
server_says 'server served 1 failed 0'
verdict 'raw handle: client certificate accepted by the makoto server requiring client certs'

for identity in rogue -; do
    makoto_server ca.pem h2
    makoto rawclient localhost ca.pem "$identity"
    refused
    client_lacks 'reply ping'
    server_says 'server served 0 failed 1'
    words='a client certificate from another CA'
    if [ "$identity" = - ]; then words='no client certificate'; fi
    verdict "NEG raw handle: $words -> makoto server requiring client certs"
done

# rustls and tls_names accept the name localhost. with its final dot, but
# OpenSSL does not. Its handshake fails (a negative status) before tls_names
# runs.
for mode in client rawclient; do
    s_server server -alpn h2
    makoto "$mode" localhost. ca.pem -
    refused
    client_says 'handshake error kind 3 status -'
    client_lacks reply
    verdict "NEG trailing dot: $mode verify localhost. is refused in the handshake (OpenSSL), not by tls_names"
done
for name in localhost. localhost; do
    s_server server
    run "$linked" s_client -connect "127.0.0.1:$port" -servername localhost -CAfile "$certs/ca.pem" \
        -verify_hostname "$name" -verify_return_error -tls1_3
    if [ "$name" = localhost ]; then
        accepted
        client_says 'Verify return code: 0 (ok)'
        verdict "trailing dot: s_client of the linked OpenSSL -verify_hostname $name"
    else
        refused
        # OpenSSL 4 refuses the option before it connects and prints nothing.
        if [ -s "$work/client" ]; then client_says 'Verify return code: 62 (hostname mismatch)'; fi
        verdict "NEG trailing dot: s_client of the linked OpenSSL -verify_hostname $name"
    fi
done

echo "$passed of $cases TLS cases passed, $omitted not run"
[ "$cases" -eq 46 ] && [ "$((passed + omitted))" -eq "$cases" ]
