#!/bin/sh
# Throwaway test PKI for the tonic conformance run, generated locally into $1 and deleted
# by run.sh afterwards: a test CA, an unrelated CA, a server certificate for localhost and
# 127.0.0.1, a client certificate, and SHA-256 pin files (the server leaf, and a wrong one).
set -eu
dir="$1"
mkdir -p "$dir"
cd "$dir"
ec() { openssl genpkey -algorithm EC -pkeyopt ec_paramgen_curve:P-256 -out "$1" 2>/dev/null; }
ec ca.key
openssl req -x509 -new -key ca.key -out ca.pem -days 2 -subj "/CN=tonic conformance test CA" \
  -addext "basicConstraints=critical,CA:TRUE" -addext "keyUsage=critical,keyCertSign,cRLSign" 2>/dev/null
ec other-ca.key
openssl req -x509 -new -key other-ca.key -out other-ca.pem -days 2 -subj "/CN=unrelated test CA" \
  -addext "basicConstraints=critical,CA:TRUE" -addext "keyUsage=critical,keyCertSign,cRLSign" 2>/dev/null
ec server.key
openssl req -new -key server.key -out server.csr -subj "/CN=localhost" 2>/dev/null
printf 'subjectAltName=DNS:localhost,IP:127.0.0.1\nextendedKeyUsage=serverAuth\nbasicConstraints=critical,CA:FALSE\nkeyUsage=critical,digitalSignature\n' > server.ext
openssl x509 -req -in server.csr -CA ca.pem -CAkey ca.key -CAcreateserial -out server.pem -days 2 -extfile server.ext 2>/dev/null
ec client.key
openssl req -new -key client.key -out client.csr -subj "/CN=tonic conformance client" 2>/dev/null
printf 'extendedKeyUsage=clientAuth\nbasicConstraints=critical,CA:FALSE\nkeyUsage=critical,digitalSignature\n' > client.ext
openssl x509 -req -in client.csr -CA ca.pem -CAkey ca.key -CAcreateserial -out client.pem -days 2 -extfile client.ext 2>/dev/null
openssl x509 -in server.pem -outform DER | openssl dgst -sha256 -binary > pin-server.bin
openssl x509 -in client.pem -outform DER | openssl dgst -sha256 -binary > pin-wrong.bin
# Two pins, the right one second.
cat pin-wrong.bin pin-server.bin > pin-both.bin
openssl verify -CAfile ca.pem server.pem client.pem > /dev/null
