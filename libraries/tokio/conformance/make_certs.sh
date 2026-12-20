#!/bin/sh
# Throwaway test PKI for the TLS conformance runs: a test CA, a second
# unrelated CA, a server certificate for localhost and 127.0.0.1, and a
# client certificate. Keys never leave the scratch directory given as $1.
set -eu
dir="$1"
mkdir -p "$dir"
cd "$dir"
openssl version > openssl.version
ec() { openssl genpkey -algorithm EC -pkeyopt ec_paramgen_curve:P-256 -out "$1" 2>/dev/null; }
ec ca.key
openssl req -x509 -new -key ca.key -out ca.pem -days 2 -subj "/CN=tokio conformance test CA" \
  -addext "basicConstraints=critical,CA:TRUE" -addext "keyUsage=critical,keyCertSign,cRLSign"
ec other-ca.key
openssl req -x509 -new -key other-ca.key -out other-ca.pem -days 2 -subj "/CN=unrelated test CA" \
  -addext "basicConstraints=critical,CA:TRUE" -addext "keyUsage=critical,keyCertSign,cRLSign"
ec server.key
openssl req -new -key server.key -out server.csr -subj "/CN=localhost"
printf 'subjectAltName=DNS:localhost,IP:127.0.0.1\nextendedKeyUsage=serverAuth\nbasicConstraints=critical,CA:FALSE\nkeyUsage=critical,digitalSignature\n' > server.ext
openssl x509 -req -in server.csr -CA ca.pem -CAkey ca.key -CAcreateserial -out server.pem -days 2 -extfile server.ext 2>/dev/null
ec client.key
openssl req -new -key client.key -out client.csr -subj "/CN=tokio conformance client"
printf 'extendedKeyUsage=clientAuth\nbasicConstraints=critical,CA:FALSE\nkeyUsage=critical,digitalSignature\n' > client.ext
openssl x509 -req -in client.csr -CA ca.pem -CAkey ca.key -CAcreateserial -out client.pem -days 2 -extfile client.ext 2>/dev/null
ec rogue.key
openssl req -new -key rogue.key -out rogue.csr -subj "/CN=rogue client"
openssl x509 -req -in rogue.csr -CA other-ca.pem -CAkey other-ca.key -CAcreateserial -out rogue.pem -days 2 -extfile client.ext 2>/dev/null
openssl verify -CAfile ca.pem server.pem client.pem
# Server certificates for the name checks (review F2): the name only in the
# subject CN, a partial wildcard, and a whole-label wildcard.
name_cert() {
  name="$1"; cn="$2"; san="$3"
  ec "$name.key"
  openssl req -new -key "$name.key" -out "$name.csr" -subj "/CN=$cn"
  {
    [ -n "$san" ] && printf 'subjectAltName=%s\n' "$san"
    printf 'extendedKeyUsage=serverAuth\nbasicConstraints=critical,CA:FALSE\nkeyUsage=critical,digitalSignature\n'
  } > "$name.ext"
  openssl x509 -req -in "$name.csr" -CA ca.pem -CAkey ca.key -CAcreateserial -out "$name.pem" -days 2 -extfile "$name.ext" 2>/dev/null
}
name_cert cnonly localhost ""
name_cert partial foo.example.test "DNS:f*.example.test"
name_cert wild a.example.test "DNS:*.example.test"
openssl verify -CAfile ca.pem cnonly.pem partial.pem wild.pem
