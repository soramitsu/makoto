#!/bin/sh
# Compare webauthn with the reference in this directory.
#   sh compare.sh
# BIN selects the Makoto tools. SANITIZE=1 adds AddressSanitizer and
# UndefinedBehaviorSanitizer.
set -eu
export LC_ALL=C
if [ "$#" -ne 0 ]; then
    echo "usage: $0" >&2
    exit 2
fi
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
bin=${BIN:-"$here/../../../target/toolchain"}
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-webauthn.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
pinned() {
    if command -v sha256sum >/dev/null 2>&1; then found=$(sha256sum < "$1"); else found=$(shasum -a 256 < "$1"); fi
    if [ "${found%% *}" != "$2" ]; then
        echo "The reference's ${1##*/} have changed." >&2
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
# The digests are those of the retired Python reference. The reference fails if
# it disagrees with an assertion of the Rust tests.
"$work/reference" records > "$work/records" 2> "$work/counts"
pinned "$work/records" 33a2d41e2f64588fd93e708a194af882d880c46164c0030fdc767a329cdb9cf6
"$work/reference" answers > "$work/answers" 2> "$work/counts"
pinned "$work/answers" e4248476b2cfcdf566ee583d3cf9a303fa35a5760978b8b9f99265b206eb3c83
cat "$work/counts"
for build in build build-checked; do
    "$bin/makoto-package" "$build" "$here" > "$work/driver.c"
    compile "$work/driver.c" "$work/driver"
    "$work/driver" < "$work/records" > "$work/results"
    cmp "$work/answers" "$work/results"
    echo "$build matched the reference on $(($(wc -l < "$work/results"))) records."
    if head -c 20 "$work/records" | "$work/driver" > /dev/null; then
        echo "The driver accepted a truncated record." >&2
        exit 1
    fi
done
# Run the linked tests and examples in a test build of the last program. The
# compiler omits an example that it cannot run and leaves a mark in the C code.
compile "$work/driver.c" "$work/tests" -DMAKOTO_TEST
"$work/tests" < /dev/null
"$bin/makoto-package" source "$here" > "$work/source.mkt"
tests=$(grep -c '^#\[test\]' "$work/source.mkt" || :)
examples=$(grep -c '^example ' "$work/source.mkt" || :)
omitted=$(grep -c '^#error unsupported Makoto example' "$work/driver.c" || :)
echo "$tests tests and $((examples - omitted)) examples held, $omitted examples omitted."
