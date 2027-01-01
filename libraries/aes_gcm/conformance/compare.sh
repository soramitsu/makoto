#!/bin/sh
# Compare aes_gcm with the reference in this directory and with OpenSSL.
#   sh compare.sh [LIBRARIES]
# LIBRARIES holds aes, ctr, ghash, polyval, subtle and zeroize. The default is
# this checkout's libraries directory. BIN selects the Makoto tools.
# SANITIZE=1 adds AddressSanitizer and UndefinedBehaviorSanitizer.
set -eu
export LC_ALL=C
if [ "$#" -gt 1 ]; then
    echo "usage: $0 [LIBRARIES]" >&2
    exit 2
fi
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
libraries=$(CDPATH='' cd "${1:-$here/../..}" && pwd -P)
bin=${BIN:-"$here/../../../target/toolchain"}
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-aes-gcm.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
digest() {
    if command -v sha256sum >/dev/null 2>&1; then sha256sum; else shasum -a 256; fi | cut -d ' ' -f 1
}
pinned() {
    if [ "$(digest < "$1")" != "$2" ]; then
        echo "${1##*/} has changed." >&2
        exit 1
    fi
}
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
"$work/reference" known
echo "The reference reproduces McGrew-Viega AES-256 cases 13-18 (seal and open)."

# The digests are those of the retired Python reference.
part() {
    "$work/reference" records "$1" > "$work/$1.records"
    pinned "$work/$1.records" "$2"
    "$work/reference" answers "$1" > "$work/$1.answers" 2> "$work/$1.counts"
    pinned "$work/$1.answers" "$3"
}
part small 9c648c24194221370d17ad87bdaed25589428691083e408091228c6591266977 a0535f91a10188ff63f69b5157b1bad0bf0679e8886ecf40889ecddeb4a10bd9
part openssl 07bd885383e64234b9b7c6ab1b8c9113ee628953322128dc40a8775651d27d21 f361a2e0f02f88883b31b2903a4d3a2d86aec4f6c4b29544fef7f8aadd6e7b49
part reduced 3460fe7890db88255c0b8880b9cf46fc36f24eb68cf4cb173292272da6dc781a e90bcbd2e6bd81e66bc33d64fc0523f5c95ce3fd8671fce4221d38a1ad72a7a8
part long 21710059e423b363e20c0e5fb4645b466b5ce0336dceb020cb75ec3603489470 8ea4fe713551f35da063a4219ab60db5ec1197e6cb805a46a0bd669b13e4b66a
part large 4e70a26da166e66b0cdd1bf2b2b602a61a693fc97b1d929e9db78cf87887a7ec 32868860c29cf1d352de7b1b4301844d6f9174ed2ceb1e54e5968ce2cbf42aeb
gzip -dc "$here/cases/openssl.gz" > "$work/openssl"
pinned "$work/openssl" 5ef32acd9d8a180e93b7a31f239e45567fc77de7b48f779774b1d91e0f81e504
{ "$work/reference" rows openssl; "$work/reference" rows large; } > "$work/rows"
cmp "$work/openssl" "$work/rows"
echo "OpenSSL 4.1.1 agreed with the reference on 13 short and 2 multi-megabyte texts."

"$work/reference" envelopes > "$work/envelopes"
found=$(grep -cFx -f "$work/envelopes" "$here/../src/envelope.spec.mkt" || :)
if [ "$found" -ne 5 ] || [ "$(wc -l < "$work/envelopes")" -ne 5 ]; then
    echo "Expected 5 envelope examples from the reference, found $found." >&2
    exit 1
fi

mkdir -p "$work/tree/aes_gcm/conformance"
cp -R "$here/../Kamotsu.toml" "$here/../src" "$work/tree/aes_gcm/"
cp -R "$here/Kamotsu.toml" "$here/src" "$work/tree/aes_gcm/conformance/"
for name in aes ctr ghash polyval subtle zeroize; do
    mkdir "$work/tree/$name"
    cp -R "$libraries/$name/Kamotsu.toml" "$libraries/$name/src" "$work/tree/$name/"
done
for build in build build-checked; do
    "$bin/makoto-package" "$build" "$work/tree/aes_gcm/conformance" > "$work/driver.c"
    compile "$work/driver.c" "$work/driver"
    for part in small openssl reduced; do
        "$work/driver" < "$work/$part.records" > "$work/results"
        cmp "$work/$part.answers" "$work/results"
        echo "$build matched the reference on $(cat "$work/$part.counts")"
    done
    # The time of a record grows with the square of its length, so the longest
    # texts run once and not with the sanitizers.
    if [ "$build" = build ] && [ "${SANITIZE:-0}" != 1 ]; then
        "$work/driver" < "$work/long.records" > "$work/results"
        cmp "$work/long.answers" "$work/results"
        echo "$build matched the reference on texts of 256 KiB + 7 bytes and 64 KiB: $(cat "$work/long.counts")"
    fi
    # A record that ends early gets status 9.
    head -c 40 "$work/small.records" | "$work/driver" > "$work/results"
    printf '\011\000\000\000\000' | cmp - "$work/results"
done
# Run the linked tests and examples in a test build of the last program. The
# compiler omits an example that it cannot run and leaves a mark in the C code.
compile "$work/driver.c" "$work/tests" -DMAKOTO_TEST
"$work/tests" < /dev/null
"$bin/makoto-package" source "$work/tree/aes_gcm/conformance" > "$work/source.mkt"
tests=$(grep -c '^#\[test\]' "$work/source.mkt" || :)
examples=$(grep -c '^example ' "$work/source.mkt" || :)
omitted=$(grep -c '^#error unsupported Makoto example' "$work/driver.c" || :)
echo "$tests tests and $((examples - omitted)) examples held, $omitted examples omitted."
