#!/bin/sh
# Compare the ipaddr library with the reference in this directory.
#   sh compare.sh
# BIN selects the Makoto tools. SANITIZE=1 adds AddressSanitizer and
# UndefinedBehaviorSanitizer to every build. That can take hours. With SAMPLE=N
# as well, only one more build has them. It reads every Nth record of each kind,
# the last and the longest ones. Two thirds of the texts are refusals, so
# it does not take all of those.
set -eu
export LC_ALL=C
if [ "$#" -ne 0 ]; then
    echo "usage: $0" >&2
    exit 2
fi
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
bin=${BIN:-"$here/../../../target/toolchain"}
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-ipaddr.XXXXXXXX")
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
same "$work/records" f107e45ba7bf23f6e763ce3c7b2a92c5c7d2acaa663352539758e8f3b42da703 records
cat > "$work/counts" <<'END'
inputs 3920706
addresses 1269897
END
for build in build build-checked; do
    "$bin/makoto-package" "$build" "$here" > "$work/harness.c"
    "$cc" "$@" "$work/harness.c" -o "$work/harness"
    "$work/harness" < "$work/records" > "$work/lines"
    "$work/reference" check < "$work/lines" > "$work/found"
    diff "$work/counts" "$work/found" >&2
    same "$work/lines" 15d1c163246853ffde53786cd3c6755f8fdc79222715fc8b71fb4e9bc9fbf39e "$build results"
    echo "$build matched 3920706 texts, of which 1269897 are addresses"
done
if [ "$sample" != 0 ]; then
    BIN=$bin sh "$here/../../conformance/sample/sanitize.sh" "$here" 1 "" "$sample" \
        "$work/records" "$work/lines"
fi
