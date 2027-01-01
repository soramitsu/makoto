#!/bin/sh
# The name and certificate checks of tokio's tls_names against a reference
# written apart from it (peer/src/names.mkt and peer/src/der.mkt).
#
# usage: names_corpus.sh NAMES PEER [SEED CASES]
#
# NAMES and PEER are the programs built from names/ and peer/. SEED chooses the
# random cases and CASES is the number of random names and of random hosts.
# The certificates are made with openssl, which also reads their names back.
# The default corpus is compared with recorded answers of inet_pton too.
set -eu
if [ "$#" -ne 2 ] && [ "$#" -ne 4 ]; then
    echo "usage: $0 NAMES PEER [SEED CASES]" >&2
    exit 2
fi
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
names=$1
peer=$2
seed=${3-1}
count=${4-20000}
openssl=${OPENSSL:-openssl}
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-names.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM

certificate() { # LABEL COMMON_NAME [NAMES]
    der=$work/certificates/$1.der
    if ! "$openssl" req -x509 -newkey ec -pkeyopt ec_paramgen_curve:P-256 -nodes -keyout "$work/key" \
        -outform DER -out "$der" -days 1 -subj "/CN=$2" ${3:+-addext "subjectAltName=$3"} 2> "$work/log"; then
        cat "$work/log" >&2
        exit 1
    fi
    "$openssl" x509 -inform DER -in "$der" -noout -ext subjectAltName 2> "$work/log" |
        awk '/Subject Alternative Name/ { print "SAN"; next }
            { n = split($0, part, ","); for (i = 1; i <= n; i++) if (sub(/^ *DNS:/, "", part[i])) print part[i] }' \
        > "$work/certificates/$1.dns"
}

mkdir "$work/certificates"
certificate cn-only localhost
certificate dns-localhost x DNS:localhost
certificate ip-only 127.0.0.1 IP:127.0.0.1,IP:::1
certificate wild w 'DNS:*.example.test'
certificate partial p 'DNS:f*.example.test'
certificate upper u DNS:WWW.Example.TEST
certificate email-and-dns e email:a@example.test,DNS:mail.example.test
certificate critical c critical,DNS:crit.example.test
certificate uri-and-dns r URI:https://example.test/,DNS:uri.example.test
certificate underscore s DNS:_srv.example.test
certificate wild-short ws 'DNS:*.test'
certificate trailing-dot td DNS:example.test.
many=
i=0
while [ "$i" -lt 150 ]; do
    many="${many}DNS:host$i.example.test,"
    i=$((i + 1))
done
certificate many m "${many}DNS:last.example.test"
certificate match-then-more mm DNS:localhost,DNS:abcd
certificate more-then-match mt DNS:abcd,DNS:localhost

"$peer" names "$here/peer/webpki.txt" "$work/certificates" "$seed" "$count" "$work/records" "$work/answers"
status=0
"$names" < "$work/records" > "$work/lines" || status=$?

platform=
if [ "$seed" = 1 ] && [ "$count" = 20000 ]; then
    platform=$work/inet_pton
    gzip -dc "$here/cases/inet_pton.gz" > "$platform"
    echo "0d06495612fabfc98f543b9cfcf7611ad5de38ec2e2cc513d82f8f0c321adeba  $platform" | shasum -a 256 -c - > "$work/log"
else
    echo "The recorded answers of inet_pton belong to seed 1 with 20000 cases: not compared"
fi

# A host is unsafe when tokio takes it for an address and the platform does
# not, because only OpenSSL would check that name. The reverse is stricter
# than the platform: tokio refuses the name before the handshake.
awk -F '\t' -v status="$status" -v platform="$platform" '
    FILENAME == ARGV[1] { got[++lines] = $0; next }
    FILENAME == platform { kind[++recorded] = $0; next }
    {
        n++
        split($2, word, " ")
        source[word[1]]++
        if (got[n] "" == $1 "") agree++
        else if (++bad <= 20) print "DISAGREE " $2 " " $3 " " $4 ": expected " $1 ", got " got[n]
        if ($2 ~ /^decision-a/ || $2 ~ /^trailing-dot-b/) print $2 ": " got[n]
        if ($2 ~ /^(host |trailing-dot-b host)/ && platform != "") {
            hosts++
            if ((got[n] == 2 && kind[hosts] != 4) || (got[n] == 3 && kind[hosts] != 6)) unsafe++
            if (got[n] != 2 && got[n] != 3 && kind[hosts] != 0) stricter++
        }
    }
    END {
        if (platform != "") printf "against inet_pton: %d hosts, unsafe %d, stricter %d\n", hosts, unsafe, stricter
        printf "records by source:"
        m = split("decision-a duplicate hand host mutated openssl random trailing-dot-b truncated webpki", order, " ")
        for (i = 1; i <= m; i++) printf " %s %d%s", order[i], source[order[i]], (i < m ? "," : "\n")
        printf "%d agree, %d disagree, harness exit %d\n", agree, bad, status
        exit bad > 0 || lines != n || n == 0 || status != 0 || unsafe > 0 || hosts != recorded
    }' "$work/lines" ${platform:+"$platform"} "$work/answers"
