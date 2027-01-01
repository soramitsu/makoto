#!/bin/sh
# Compare url with the reference in this directory.
#   sh compare.sh
# BIN selects the Makoto tools. SANITIZE=1 adds AddressSanitizer and
# UndefinedBehaviorSanitizer to every build. That takes many hours. With
# SAMPLE=N as well, only one more build has them. It reads every Nth record of
# each kind, the last and longest ones, and all refused URLs.
set -eu
export LC_ALL=C
if [ "$#" -ne 0 ]; then
    echo "usage: $0" >&2
    exit 2
fi
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
bin=${BIN:-"$here/../../../target/toolchain"}
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-url.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
pinned() {
    if command -v sha256sum >/dev/null 2>&1; then found=$(sha256sum < "$1"); else found=$(shasum -a 256 < "$1"); fi
    if [ "${found%% *}" != "$2" ]; then
        echo "The reference's ${1##*/} have changed." >&2
        exit 1
    fi
}
sample=0
if [ "${SANITIZE:-0}" = 1 ]; then sample=${SAMPLE:-0}; fi
compile() {
    source=$1
    output=$2
    shift 2
    if [ "${SANITIZE:-0}" = 1 ] && [ "$sample" = 0 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" -std=c11 -O2 -Werror=return-type "$@" "$source" -o "$output"
}
"$bin/makoto-package" build "$here/reference" > "$work/reference.c"
compile "$work/reference.c" "$work/reference"
# The digests are those of the retired Python reference.
"$work/reference" records > "$work/records"
pinned "$work/records" 0443c51b06cd2aabdb1b5e6dd98a75bc2b55dace0e7e9df4cf82e34121ca6d6f
"$work/reference" answers "$work/records" > "$work/answers" 2> "$work/counts"
pinned "$work/answers" 75c1e37a71da8eb4d8e86d4fc3d7b9165ca5d6751e1ee45d748b5a61a9cfb383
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
if [ "$sample" != 0 ]; then
    BIN=$bin sh "$here/../../conformance/sample/sanitize.sh" "$here" 3 "U 0 " "$sample" \
        "$work/records" "$work/answers"
fi
