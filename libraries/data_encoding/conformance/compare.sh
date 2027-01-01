#!/bin/sh
# Compare the data_encoding library with the reference in this directory.
#   sh compare.sh
# BIN selects the Makoto tools. SANITIZE=1 adds AddressSanitizer and
# UndefinedBehaviorSanitizer to every build. That can take hours. With SAMPLE=N
# as well, only one more build has them. It reads every Nth record of each kind,
# the last and the longest ones. Seven of eight texts are refusals, so it does
# not take all of those.
set -eu
export LC_ALL=C
if [ "$#" -ne 0 ]; then
    echo "usage: $0" >&2
    exit 2
fi
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
bin=${BIN:-"$here/../../../target/toolchain"}
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-data-encoding.XXXXXXXX")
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
same "$work/records" ba1bf9abceb679018f419d46af11760a4256d55f031b10dbd8494d539f4d2813 records
cat > "$work/counts" <<'END'
encode records 20256
decode records 124602
unpadded accepted 38401
padded accepted 34583
trailing 11855
concatenated 1420
nopad-equals 19895
END
for build in build build-checked; do
    "$bin/makoto-package" "$build" "$here" > "$work/harness.c"
    "$cc" "$@" "$work/harness.c" -o "$work/harness"
    "$work/harness" < "$work/records" > "$work/lines"
    "$work/reference" check < "$work/lines" > "$work/found"
    diff "$work/counts" "$work/found" >&2
    same "$work/lines" 8e9da8b4c29ad359c9deba9ced48d54a00e8be0452e017f4df949dc635396f93 "$build results"
    echo "$build matched 20256 encodings and 124602 texts in both alphabets"
done
if [ "$sample" != 0 ]; then
    BIN=$bin sh "$here/../../conformance/sample/sanitize.sh" "$here" 2 "" "$sample" \
        "$work/records" "$work/lines"
fi
