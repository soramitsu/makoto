#!/bin/sh
# Compare ciborium with the reference in this directory.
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
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-ciborium.XXXXXXXX")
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
# The CPU time of the driver for the maps early or late, in steps of 10 ms.
cost() {
    ( time -p "$work/driver" < "$work/$1.input" > "$work/results" ) 2> "$work/time"
    cmp "$work/$1.lines" "$work/results" >&2 || exit 1
    awk '/^user/ { print int($2 * 100 + 0.5) }' "$work/time"
}
"$bin/makoto-package" build "$here/reference" > "$work/reference.c"
compile "$work/reference.c" "$work/reference"
# The digests are those of the retired Python reference.
"$work/reference" records > "$work/records"
pinned "$work/records" 8d6e34416e85ffd0f343ae357b849e56420ccc55d49f2cfc31aac8b360aa62be
"$work/reference" answers > "$work/answers" 2>/dev/null
pinned "$work/answers" 6fc9fd78e9c62e311a92e826a9ac6339792739c04658536f9c4f18531bde199a
echo "The reference reproduces RFC 8949, appendix A, and the gateway's examples."
eight() {
    cat "$1" "$1" "$1" "$1" "$1" "$1" "$1" "$1"
}
for order in early late; do
    "$work/reference" records "$order" > "$work/$order.records"
    "$work/reference" answers "$order" > "$work/$order.answers"
    pinned "$work/$order.answers" d770cf29df3a44772ec8357737646d09e609f91d9a58b5bfdc385a1f8fc31b4f
    # The 100 maps of one file take too little time to measure.
    eight "$work/$order.records" > "$work/$order.input"
    eight "$work/$order.answers" > "$work/$order.lines"
done
pinned "$work/early.records" 6a0a19c8ca2bf3992ace31a57c75eeeb61aef2d98619a5a9703117a0ced861ce
pinned "$work/late.records" 151ae6b576c202f9ffd0ebb2e102df47f5a7f176a988e49cd4df226d6d2faeee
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
    # The sender chooses the order of a map's entries. A large value ahead of
    # many small ones may not cost much more than behind them. The least of
    # three ratios counts.
    least=
    for _try in 1 2 3; do
        early=$(cost early)
        late=$(cost late)
        if [ "$late" -lt 10 ]; then
            echo "The entry-order maps took too little time to compare: ${late}0 ms." >&2
            exit 1
        fi
        ratio=$((early * 10 / late))
        if [ -z "$least" ] || [ "$ratio" -lt "$least" ]; then least=$ratio; fi
    done
    echo "$build takes $((least / 10)).$((least % 10)) times as long for a large first value as for a large last value."
    if [ "$least" -gt 40 ]; then
        echo "The check for duplicate keys steps over the values once per key." >&2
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
