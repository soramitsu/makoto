#!/bin/sh
# Compare the uuid library with the reference in this directory.
#   sh compare.sh
# BIN selects the Makoto tools. SANITIZE=1 adds AddressSanitizer and
# UndefinedBehaviorSanitizer to every build. That can take hours. With SAMPLE=N
# as well, only one more build has them. It reads every Nth record of each kind,
# the last and longest ones, and all refusals.
set -eu
export LC_ALL=C
if [ "$#" -ne 0 ]; then
    echo "usage: $0" >&2
    exit 2
fi
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
bin=${BIN:-"$here/../../../target/toolchain"}
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-uuid.XXXXXXXX")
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
same "$work/records" 6b26a8cb8ae50af2fc26d28cdd7672ae65f9734866a496f69ea0e35074a3b00e records
cat > "$work/counts" <<'END'
texts 250059
accepted 207800
canonical 50617
byte records 25006
urn-case 51417
python-lenient 8998
END
for build in build build-checked; do
    "$bin/makoto-package" "$build" "$here" > "$work/harness.c"
    "$cc" "$@" "$work/harness.c" -o "$work/harness"
    "$work/harness" < "$work/records" > "$work/lines"
    "$work/reference" check < "$work/lines" > "$work/found"
    diff "$work/counts" "$work/found" >&2
    same "$work/lines" e44889faeb0de068c6a99af48b2fbe2460d583af6834914e32524e49aae4651b "$build results"
    echo "$build matched 250059 text records and 25006 byte records"
done
if [ "$sample" != 0 ]; then
    BIN=$bin sh "$here/../../conformance/sample/sanitize.sh" "$here" 2 "T 0" "$sample" \
        "$work/records" "$work/lines"
fi
