#!/bin/sh
# Compare pem with the reference in this directory and with OpenSSL.
#   sh compare.sh [LIBRARIES [KEYS]]
# LIBRARIES holds the pinned zeroize. The default is this checkout's libraries
# directory. KEYS is the number of Ed25519 and of P-256 keys that OpenSSL makes
# for this run, 24 by default. BIN selects the Makoto tools and OPENSSL the
# openssl program. SANITIZE=1 adds AddressSanitizer and
# UndefinedBehaviorSanitizer.
set -eu
export LC_ALL=C
keys=${2-24}
case $keys in
    ''|0*|*[!0-9]*|????*) set -- x x x ;;
esac
if [ "$#" -gt 2 ]; then
    echo "usage: $0 [LIBRARIES [KEYS]]" >&2
    exit 2
fi
openssl=${OPENSSL:-openssl}
if ! "$openssl" version > /dev/null; then
    echo "This test needs OpenSSL." >&2
    exit 1
fi
umask 077
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
libraries=$(CDPATH='' cd "${1:-$here/../..}" && pwd -P)
bin=${BIN:-"$here/../../../target/toolchain"}
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-pem.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
compile() {
    source=$1
    output=$2
    shift 2
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" -std=c11 -O2 -Werror=return-type "$@" "$source" -o "$output"
}
"$bin/makoto-package" build "$here/reference" > "$work/reference.c"
compile "$work/reference.c" "$work/reference"

mkdir -p "$work/tree/pem/conformance" "$work/tree/zeroize"
cp -R "$here/../Kamotsu.toml" "$here/../src" "$work/tree/pem/"
cp -R "$here/Kamotsu.toml" "$here/src" "$work/tree/pem/conformance/"
cp -R "$libraries/zeroize/Kamotsu.toml" "$libraries/zeroize/src" "$work/tree/zeroize/"

# The keys are made for this run and removed with $work.
d=$work/keys
mkdir "$d"
n=1
while [ "$n" -le "$keys" ]; do
    "$openssl" genpkey -algorithm ed25519 -out "$d/ed-$n.key"
    "$openssl" pkey -in "$d/ed-$n.key" -pubout -out "$d/ed-$n.pub"
    "$openssl" pkey -in "$d/ed-$n.key" -noout -text > "$d/ed-$n.text"
    "$openssl" genpkey -algorithm EC -pkeyopt ec_paramgen_curve:P-256 -out "$d/ec-$n.key"
    "$openssl" pkey -in "$d/ec-$n.key" -pubout -out "$d/ec-$n.pub"
    "$openssl" ec -in "$d/ec-$n.key" -out "$d/ec-$n.sec1" 2>/dev/null
    "$openssl" ec -in "$d/ec-$n.key" -no_public -out "$d/ec-$n.nopub" 2>/dev/null
    "$openssl" pkey -in "$d/ec-$n.key" -noout -text > "$d/ec-$n.text"
    n=$((n + 1))
done
# Three keys whose scalar happens to start with a zero, about 1 in 256, and
# twelve with a scalar chosen by the reference. OpenSSL computes their points.
n=1
tries=0
while [ "$n" -le 15 ]; do
    if [ "$n" -le 3 ]; then
        tries=$((tries + 1))
        if [ "$tries" -gt 6000 ]; then
            echo "No key with a short scalar in 6000." >&2
            exit 1
        fi
        "$openssl" genpkey -algorithm EC -pkeyopt ec_paramgen_curve:P-256 -outform DER -out "$work/source"
        "$work/reference" zero "$work/source" || continue
    else
        "$work/reference" chosen $((n - 3)) > "$work/source"
    fi
    "$openssl" ec -inform DER -in "$work/source" -outform DER -out "$d/short-$n.sec1der" 2>/dev/null
    "$openssl" ec -inform DER -in "$work/source" -out "$d/short-$n.sec1" 2>/dev/null
    "$openssl" pkey -inform DER -in "$d/short-$n.sec1der" -outform DER -out "$d/short-$n.keyder"
    "$openssl" pkey -inform DER -in "$d/short-$n.sec1der" -out "$d/short-$n.key"
    "$openssl" pkey -inform DER -in "$d/short-$n.sec1der" -noout -text > "$d/short-$n.text"
    n=$((n + 1))
done
echo "OpenSSL made $keys Ed25519 and $keys P-256 keys, and 15 with short scalars (3 found in $tries)."
# OpenSSL must read the same keys from the encodings that the reference builds.
"$work/reference" forms "$d" "$keys"
for form in "$d"/form-*.der; do
    "$openssl" pkey -inform DER -in "$form" -noout -text > "${form%.der}.text"
done
"$work/reference" view "$d" "$keys"

"$work/reference" records "$d" "$keys" > "$work/records"
"$work/reference" answers "$work/records" > "$work/answers"
for build in build build-checked; do
    "$bin/makoto-package" "$build" "$work/tree/pem/conformance" > "$work/driver.c"
    compile "$work/driver.c" "$work/driver"
    "$work/driver" < "$work/records" > "$work/results"
    cmp "$work/answers" "$work/results"
    echo "$build matched the reference on $(($(wc -l < "$work/results"))) records."
    if head -c 5 "$work/records" | "$work/driver" > /dev/null; then
        echo "The driver accepted a truncated record." >&2
        exit 1
    fi
done
# Run the linked tests and examples in a test build of the last program. The
# compiler omits an example that it cannot run and leaves a mark in the C code.
compile "$work/driver.c" "$work/tests" -DMAKOTO_TEST
"$work/tests" < /dev/null
"$bin/makoto-package" source "$work/tree/pem/conformance" > "$work/source.mkt"
tests=$(grep -c '^#\[test\]' "$work/source.mkt" || :)
examples=$(grep -c '^example ' "$work/source.mkt" || :)
omitted=$(grep -c '^#error unsupported Makoto example' "$work/driver.c" || :)
echo "$tests tests and $((examples - omitted)) examples held, $omitted examples omitted."
