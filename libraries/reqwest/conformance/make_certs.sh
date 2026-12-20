#!/bin/sh
# Throwaway test PKI for the reqwest conformance runs, written to the scratch
# directory $1 and deleted by the caller afterwards:
#   ca.pem/ca.key            test CA
#   other-ca.pem/.key        an unrelated CA
#   server.pem/.key          localhost + 127.0.0.1, signed by the test CA
#   wrong.pem/.key           wrong.example only, signed by the test CA
#   expired.pem/.key         localhost + 127.0.0.1, expired in 2020
#   client.pem/.key          client certificate signed by the test CA
#   rogue.pem/.key           client certificate signed by the unrelated CA
#   server-chain.pem         server.pem (leaf only; the CA is the root)
#   cnonly.pem/.key          subject CN=localhost and no subjectAltName
#   wild.pem/.key            DNS:*.a.localhost
#   partial.pem/.key         DNS:f*.a.localhost (a partial wildcard)
#   multi.pem, ipsan.pem, trailing.pem   more SAN shapes for the name corpus
#   <name>.der               DER copies of the leaves above, for `rqc names`
#   empty.pem                an empty file (an empty trust list)
# Keys are unencrypted PKCS#8 EC P-256 and never leave $1.
set -eu
dir="$1"
mkdir -p "$dir"
cd "$dir"
openssl version > openssl.version
ec() { openssl genpkey -algorithm EC -pkeyopt ec_paramgen_curve:P-256 -out "$1" 2>/dev/null; }
ca() {
  ec "$1.key"
  openssl req -x509 -new -key "$1.key" -out "$1.pem" -days 2 -subj "/CN=$2" \
    -addext "basicConstraints=critical,CA:TRUE" -addext "keyUsage=critical,keyCertSign,cRLSign"
}
leaf() { # name signer-prefix extfile [extra x509 options]
  name="$1"; signer="$2"; ext="$3"; shift 3
  ec "$name.key"
  openssl req -new -key "$name.key" -out "$name.csr" -subj "/CN=${CN:-$name}"
  openssl x509 -req -in "$name.csr" -CA "$signer.pem" -CAkey "$signer.key" -CAcreateserial \
    -out "$name.pem" -extfile "$ext" "$@" 2>/dev/null
}
ca ca "reqwest conformance test CA"
ca other-ca "unrelated test CA"
printf 'subjectAltName=DNS:localhost,IP:127.0.0.1\nextendedKeyUsage=serverAuth\nbasicConstraints=critical,CA:FALSE\nkeyUsage=critical,digitalSignature\n' > server.ext
printf 'subjectAltName=DNS:wrong.example\nextendedKeyUsage=serverAuth\nbasicConstraints=critical,CA:FALSE\nkeyUsage=critical,digitalSignature\n' > wrong.ext
printf 'extendedKeyUsage=clientAuth\nbasicConstraints=critical,CA:FALSE\nkeyUsage=critical,digitalSignature\n' > client.ext
leaf server ca server.ext -days 2
leaf wrong ca wrong.ext -days 2
leaf expired ca server.ext -not_before 20200101000000Z -not_after 20200102000000Z
leaf client ca client.ext -days 2
leaf rogue other-ca client.ext -days 2
cp server.pem server-chain.pem
srv='extendedKeyUsage=serverAuth\nbasicConstraints=critical,CA:FALSE\nkeyUsage=critical,digitalSignature\n'
printf "$srv" > cnonly.ext
printf "subjectAltName=DNS:*.a.localhost\n$srv" > wild.ext
printf "subjectAltName=DNS:f*.a.localhost\n$srv" > partial.ext
printf "subjectAltName=DNS:one.test,DNS:Two.Example.Test,IP:127.0.0.1,email:x@y.test\n$srv" > multi.ext
printf "subjectAltName=IP:127.0.0.1\n$srv" > ipsan.ext
printf "subjectAltName=DNS:localhost.\n$srv" > trailing.ext
CN=localhost leaf cnonly ca cnonly.ext -days 2
leaf wild ca wild.ext -days 2
leaf partial ca partial.ext -days 2
leaf multi ca multi.ext -days 2
CN=localhost leaf ipsan ca ipsan.ext -days 2
leaf trailing ca trailing.ext -days 2
for n in server wrong cnonly wild partial multi ipsan trailing; do
  openssl x509 -in "$n.pem" -outform DER -out "$n.der"
done
: > empty.pem
openssl verify -CAfile ca.pem server.pem wrong.pem client.pem cnonly.pem wild.pem partial.pem
openssl x509 -in expired.pem -noout -enddate
