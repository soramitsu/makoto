#!/bin/sh
# Compare the chrono library with the reference in this directory.
#   sh compare.sh
# BIN selects the Makoto tools. SANITIZE=1 adds AddressSanitizer and
# UndefinedBehaviorSanitizer to every build. That can take hours. With SAMPLE=N
# as well, only one more build has them. It reads every Nth record of each kind,
# the last and longest ones, and all texts that the four parsers refuse.
set -eu
export LC_ALL=C
if [ "$#" -ne 0 ]; then
    echo "usage: $0" >&2
    exit 2
fi
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
bin=${BIN:-"$here/../../../target/toolchain"}
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-chrono.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
set -- -std=c11 -O2 -Werror=return-type
sample=0
if [ "${SANITIZE:-0}" = 1 ]; then
    sample=${SAMPLE:-0}
    if [ "$sample" = 0 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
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
build_c() {
    "$bin/makoto-package" "$1" "$2" > "$work/program.c"
    shift 2
    "${CC:-cc}" "$@" "$work/program.c" -o "$work/program"
}
entries=$here/cases/entries.tsv
items=$here/cases/items.tsv
same "$entries" 5c3a6be1f6f27f1b0026ed9afe1231657332bb439fab5e68c8d877d3d0dfa1e9 "expectations for the entries"
same "$items" 2582cc16163b3d274e9b94496273bc699b5491ca396f07d6dab498a2c674cab1 "expectations for lists of items"
build_c build "$here/reference" "$@"
mv "$work/program" "$work/reference"
"$work/reference" records "$entries" > "$work/records"
"$work/reference" lines "$entries" > "$work/expected"
same "$work/records" bdec2b421f30b1c4af6c002d602d5b67f3a1535829ea99cfa6e6ddf7d0be54f5 records
same "$work/expected" 26b4a253927ed636973c863dd28a961b6afae851926d67aafb02f6036fea4f99 "expected lines"
for build in build build-checked; do
    build_c "$build" "$here" "$@"
    "$work/program" < "$work/records" > "$work/lines"
    "$work/reference" report "$entries" "$items" < "$work/lines" > "$work/found" || {
        cat "$work/found" >&2
        exit 1
    }
    diff "$here/cases/expected.txt" "$work/found" >&2
    echo "$build matched $(wc -l < "$work/lines" | tr -d ' ') records"
done
cat "$work/found"
if [ "$sample" != 0 ]; then
    BIN=$bin sh "$here/../../conformance/sample/sanitize.sh" "$here" 2 "P 0 0 0 0 " "$sample" \
        "$work/records" "$work/expected"
fi
