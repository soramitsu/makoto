#!/bin/sh
# Compare the language_tags library with the reference in this directory.
#   sh compare.sh
# BIN selects the Makoto tools. SANITIZE=1 adds AddressSanitizer and
# UndefinedBehaviorSanitizer to every build. That can take hours. With SAMPLE=N
# as well, only one more build has them. It reads every Nth record of each kind,
# the last and longest ones, and all refused tags.
set -eu
export LC_ALL=C
if [ "$#" -ne 0 ]; then
    echo "usage: $0" >&2
    exit 2
fi
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
bin=${BIN:-"$here/../../../target/toolchain"}
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-language-tags.XXXXXXXX")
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
cc=${CC:-cc}
digest() {
    if command -v sha256sum >/dev/null 2>&1; then sha256sum; else shasum -a 256; fi | cut -d ' ' -f 1
}
same() {
    if [ "$(digest < "$1")" != "$2" ]; then
        echo "The $3 differ from the pinned digest." >&2
        exit 1
    fi
}
"$bin/makoto-package" build "$here/reference" > "$work/reference.c"
"$cc" "$@" "$work/reference.c" -o "$work/reference"
"$work/reference" records > "$work/records"
same "$work/records" 8d51af36eddd8bb0a473f9e00f21b56e1b49aa49a8fccf262535ff9f18e2ad9c records
cat > "$work/counts" <<'END'
records 984597
items 83158
END
for build in build build-checked; do
    "$bin/makoto-package" "$build" "$here" > "$work/harness.c"
    "$cc" "$@" "$work/harness.c" -o "$work/harness"
    "$work/harness" < "$work/records" > "$work/lines"
    "$work/reference" check < "$work/lines" > "$work/found"
    diff "$work/counts" "$work/found" >&2
    same "$work/lines" 0caea53595ddeacb416437f8372718881fed6d9e16d83a0b84d6a7ffa7fc3592 "$build results"
    echo "$build matched 984597 records with 83158 kept items"
done
if [ "$sample" != 0 ]; then
    BIN=$bin sh "$here/../../conformance/sample/sanitize.sh" "$here" 3 "T 0" "$sample" \
        "$work/records" "$work/lines"
fi
