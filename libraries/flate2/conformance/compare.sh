#!/bin/sh
# Compare the flate2 library with the models of zlib and gzip in this directory.
# A stream of empty blocks may take at most 10 times the processor time of a
# stream of the same size with long blocks.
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
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-flate2.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
set -- -std=c11 -O2 -Werror=return-type
if [ "${SANITIZE:-0}" = 1 ]; then
    set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
fi
digest() {
    if command -v sha256sum >/dev/null 2>&1; then sha256sum; else shasum -a 256; fi | cut -d ' ' -f 1
}
same() {
    if [ "$(digest < "$1")" != "$2" ]; then
        echo "The $3 differ from the pinned digest." >&2
        exit 1
    fi
}
gzip -dc "$here/cases/text.gz" > "$work/text"
same "$work/text" 72f3cff84332322b3dea2d07407d88861b4b25cba367370b70399db43dffb6ca "text input bytes"
same "$here/cases/malformed.tsv" 42b12257139411d6dc551b6203654894178175480adbcb0fe4b0062d217d8b4c "malformed streams"
# Print the processor time that the driver takes for a stream, and check its
# answer: the first eight bytes are the status.
cost() { # STREAM STATUS
    { time -p "$work/driver" inflate 8388608 < "$1" > "$work/record" || true; } 2> "$work/time"
    if [ "$(head -c 8 "$work/record" | od -An -v -tx1 | tr -d ' \n')" != "$2" ]; then
        echo "The driver gave another status for the $(basename "$1") blocks." >&2
        exit 1
    fi
    awk '$1 == "user" { print $2 }' "$work/time"
}
# The driver and two streams of the same size. Four empty fixed blocks have
# five bytes.
"$bin/makoto-package" build "$here" > "$work/driver.c"
"${CC:-cc}" "$@" "$work/driver.c" -o "$work/driver"
for build in build build-checked; do
    "$bin/makoto-package" "$build" "$here/reference" > "$work/reference.c"
    "${CC:-cc}" "$@" "$work/reference.c" -o "$work/reference"
    "$work/reference" "$work/text" "$here/cases/malformed.tsv" > "$work/found"
    diff "$here/cases/expected.txt" "$work/found" >&2
    echo "$build passed every check"
    cat "$work/found"
done
"$work/reference" raw "$work/text" > "$work/raw"
size=$(($(wc -c < "$work/raw") / 5 * 5 - 5))
printf '\002\010\040\200\000' > "$work/empty"
while [ "$(wc -c < "$work/empty")" -lt "$size" ]; do
    cat "$work/empty" "$work/empty" > "$work/twice"
    mv "$work/twice" "$work/empty"
done
head -c "$size" "$work/empty" > "$work/twice"
{ cat "$work/twice"; printf '\003\000'; } > "$work/empty"
head -c $((size + 2)) "$work/raw" > "$work/long"
: > "$work/pairs"
for run in 1 2 3; do
    # The empty blocks give status 0. The long stream is cut short: -6004.
    empty=$(cost "$work/empty" 0000000000000000)
    long=$(cost "$work/long" ffffffffffffe88c)
    echo "$empty $long" >> "$work/pairs"
done
awk '
    $2 > 0 && (least == "" || $1 / $2 < least) { least = $1 / $2 }
    END {
        if (least == "") { print "The long stream took no measurable time."; exit 1 }
        printf "empty blocks take %.1f times as long as long blocks of the same size\n", least
        if (least > 10) { print "That is more than 10 times."; exit 1 }
    }' "$work/pairs"
