#!/bin/sh
# Compare rsa with the archived answers of the Python reference.
#   sh compare.sh [LIBRARIES]
# LIBRARIES holds the pinned sha2. The default is this checkout's libraries
# directory. BIN selects the Makoto tools. SANITIZE=1 adds AddressSanitizer
# and UndefinedBehaviorSanitizer. KEEP names a file for the ordinary driver.
set -eu
export LC_ALL=C
if [ "$#" -gt 1 ]; then
    echo "usage: $0 [LIBRARIES]" >&2
    exit 2
fi
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
libraries=$(CDPATH='' cd "${1:-$here/../..}" && pwd -P)
bin=${BIN:-"$here/../../../target/toolchain"}
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-rsa.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
archived() {
    gzip -dc "$here/cases/$1.gz" > "$work/$1"
    if command -v sha256sum >/dev/null 2>&1; then found=$(sha256sum < "$work/$1"); else found=$(shasum -a 256 < "$work/$1"); fi
    if [ "${found%% *}" != "$2" ]; then
        echo "The archived $1 have changed." >&2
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
archived records ea37d88a35e210d6927f17bdf6f29e1239ebc2e643a54600cdd031231cbdd296
archived answers f661ba5f0215ba54634349332ad5b92d3fae64e7d358a12fa723a80427f6b48e
mkdir -p "$work/tree/rsa/conformance" "$work/tree/sha2"
cp -R "$here/../Kamotsu.toml" "$here/../src" "$work/tree/rsa/"
cp -R "$here/Kamotsu.toml" "$here/src" "$work/tree/rsa/conformance/"
cp -R "$libraries/sha2/Kamotsu.toml" "$libraries/sha2/src" "$work/tree/sha2/"
# Each line has a label, a tab and the expected answer.
cut -f 1 "$work/answers" > "$work/labels"
for build in build build-checked; do
    "$bin/makoto-package" "$build" "$work/tree/rsa/conformance" > "$work/driver.c"
    compile "$work/driver.c" "$work/driver"
    "$work/driver" < "$work/records" > "$work/results"
    paste "$work/labels" "$work/results" > "$work/labelled"
    diff "$work/answers" "$work/labelled" >&2
    echo "$build matched $(($(wc -l < "$work/results"))) records, $(grep -c '	1$' "$work/labelled") of them accepted."
    # A record that ends early must fail.
    if head -c 700 "$work/records" | "$work/driver" > /dev/null; then
        echo "The driver accepted a truncated record." >&2
        exit 1
    fi
    if [ "$build" = build ] && [ -n "${KEEP-}" ]; then cp "$work/driver" "$KEEP"; fi
done
# Run the linked tests and examples in a test build of the last program. The
# compiler omits an example that it cannot run and leaves a mark in the C code.
compile "$work/driver.c" "$work/tests" -DMAKOTO_TEST
"$work/tests" < /dev/null
"$bin/makoto-package" source "$work/tree/rsa/conformance" > "$work/source.mkt"
tests=$(grep -c '^#\[test\]' "$work/source.mkt" || :)
examples=$(grep -c '^example ' "$work/source.mkt" || :)
omitted=$(grep -c '^#error unsupported Makoto example' "$work/driver.c" || :)
echo "$tests tests and $((examples - omitted)) examples held, $omitted examples omitted."
