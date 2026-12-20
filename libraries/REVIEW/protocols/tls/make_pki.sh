#!/bin/sh
# Throwaway PKI for the TLS review matrix (libraries/tokio over host_net.c).
# Every key is generated here, used against loopback only, and deleted with the
# directory. Usage: sh make_pki.sh DIR
set -eu
dir="$1"
mkdir -p "$dir"
cd "$dir"
ec() { openssl genpkey -algorithm EC -pkeyopt ec_paramgen_curve:P-256 -out "$1" 2>/dev/null; }

# Root CA and an unrelated CA.
ec ca.key
openssl req -x509 -new -key ca.key -out ca.pem -days 30 -subj "/CN=review root CA" \
  -addext "basicConstraints=critical,CA:TRUE" -addext "keyUsage=critical,keyCertSign,cRLSign"
ec other.key
openssl req -x509 -new -key other.key -out other.pem -days 30 -subj "/CN=review other CA" \
  -addext "basicConstraints=critical,CA:TRUE" -addext "keyUsage=critical,keyCertSign,cRLSign"
# A "root" whose basicConstraints say CA:FALSE, used as a trust anchor.
ec notca.key
openssl req -x509 -new -key notca.key -out notca.pem -days 30 -subj "/CN=review not-a-CA root" \
  -addext "basicConstraints=critical,CA:FALSE" -addext "keyUsage=critical,keyCertSign,digitalSignature"

# leaf NAME ISSUER SAN EKU [extra x509 args]
leaf() {
  name="$1"; issuer="$2"; san="$3"; eku="$4"; shift 4
  ec "$name.key"
  openssl req -new -key "$name.key" -out "$name.csr" -subj "/CN=${CN:-localhost}"
  {
    [ -n "$san" ] && printf 'subjectAltName=%s\n' "$san"
    [ -n "$eku" ] && printf 'extendedKeyUsage=%s\n' "$eku"
    printf 'basicConstraints=critical,CA:FALSE\nkeyUsage=critical,digitalSignature\n'
  } > "$name.ext"
  openssl x509 -req -in "$name.csr" -CA "$issuer.pem" -CAkey "$issuer.key" -CAcreateserial \
    -out "$name.pem" -extfile "$name.ext" "$@" 2>/dev/null
}
SAN_OK="DNS:localhost,IP:127.0.0.1,IP:::1"

leaf good ca "$SAN_OK" serverAuth -days 30
leaf expired ca "$SAN_OK" serverAuth -not_before 20200101000000Z -not_after 20200201000000Z
leaf future ca "$SAN_OK" serverAuth -not_before 20991201000000Z -not_after 20991231000000Z
CN=localhost leaf cnonly ca "" serverAuth -days 30
CN=127.0.0.1 leaf cnip ca "" serverAuth -days 30
leaf ipdns ca "DNS:127.0.0.1" serverAuth -days 30
leaf clientonly ca "$SAN_OK" clientAuth -days 30
leaf partial ca "DNS:f*.example.test" serverAuth -days 30
leaf wild ca "DNS:*.example.test" serverAuth -days 30
leaf undernotca notca "$SAN_OK" serverAuth -days 30
leaf byother other "$SAN_OK" serverAuth -days 30

# Intermediates: one with CA:FALSE, one with no basicConstraints but keyCertSign, one good.
inter() {
  name="$1"; ext="$2"
  ec "$name.key"
  openssl req -new -key "$name.key" -out "$name.csr" -subj "/CN=review $name"
  printf '%b' "$ext" > "$name.ext"
  openssl x509 -req -in "$name.csr" -CA ca.pem -CAkey ca.key -CAcreateserial -out "$name.pem" \
    -days 30 -extfile "$name.ext" 2>/dev/null
}
inter inter_ok 'basicConstraints=critical,CA:TRUE\nkeyUsage=critical,keyCertSign,cRLSign\n'
inter inter_false 'basicConstraints=critical,CA:FALSE\nkeyUsage=critical,keyCertSign,cRLSign\n'
inter inter_nobc 'keyUsage=critical,keyCertSign,cRLSign\n'
leaf via_ok inter_ok "$SAN_OK" serverAuth -days 30
leaf via_false inter_false "$SAN_OK" serverAuth -days 30
leaf via_nobc inter_nobc "$SAN_OK" serverAuth -days 30
cat via_ok.pem inter_ok.pem > via_ok.chain
cat via_false.pem inter_false.pem > via_false.chain
cat via_nobc.pem inter_nobc.pem > via_nobc.chain

# Client certificates for the server-side cases.
leaf client ca "" clientAuth -days 30
leaf client_expired ca "" clientAuth -not_before 20200101000000Z -not_after 20200201000000Z
leaf client_serveronly ca "" serverAuth -days 30
leaf client_via_false inter_false "" clientAuth -days 30
cat client_via_false.pem inter_false.pem > client_via_false.chain

# Trust bundles: empty, garbage, valid CA followed by a corrupt PEM block,
# valid CA followed by plain text, a private key only.
: > empty.pem
printf 'this is not a certificate\n' > garbage.pem
{ cat ca.pem; printf -- '-----BEGIN CERTIFICATE-----\nAAAA\n-----END CERTIFICATE-----\n'; } > ca_then_corrupt.pem
{ cat ca.pem; printf 'trailing words\n'; } > ca_then_text.pem
cp ca.key key_only.pem
rm -f ./*.csr ./*.srl
echo pki ready
