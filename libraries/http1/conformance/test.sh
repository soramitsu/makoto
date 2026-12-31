#!/bin/sh
# Compare the http1 library with the reference in reference/.
#   sh test.sh              the hand-written cases and 20000 random ones
#   sh test.sh SEED CASES   random cases only
# BIN selects the Makoto tools. SANITIZE=1 adds the C sanitizers.
set -eu
if [ "$#" -ne 0 ] && [ "$#" -ne 2 ]; then
    echo "usage: $0 [SEED CASES]" >&2
    exit 2
fi
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
bin=${BIN:-"$here/../../../target/toolchain"}
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-http1.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
digest() {
    if command -v sha256sum >/dev/null 2>&1; then sha256sum; else shasum -a 256; fi | cut -d ' ' -f 1
}
build() {
    "$bin/makoto-package" build-checked "$1" > "$work/$2.c"
    set -- "$work/$2.c" -o "$work/$2"
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" -std=c11 -O1 -Werror=return-type "$@"
}
build "$here" library
build "$here/reference" reference

# The library's contracts are checked, so a fault also stops the harness.
compare() {
    "$work/reference" calls "$@" > "$work/calls"
    "$work/library" < "$work/calls" > "$work/lines"
    "$work/reference" compare "$@" < "$work/lines"
}
if [ "$#" -eq 2 ]; then
    compare fuzz "$1" "$2"
    exit 0
fi

# The digests are of the calls and lines of the retired Python reference,
# with the padded lengths and the limit of 64 digits added there as well.
pinned() {
    calls=$1
    lines=$2
    shift 2
    compare "$@"
    test "$(digest < "$work/calls")" = "$calls"
    "$work/reference" expected "$@" | digest > "$work/digest"
    test "$(cat "$work/digest")" = "$lines"
}
pinned 45568a867353c011c72bc0ce9ef2c5d1c886dd02476abf9554f9c62c6bb417f9 \
    fecc92cc8ada41aaf83ff059389384eaaa8e9f9c52ae4efddfddddf2f3926259 fuzz 1 20000
pinned 6f2d5186327f9ad6bb777097fc58de16a25686c304439924675e4466c3a0650a \
    4ce8ec16f487f3f57aaaf1e3fa5f15d4465198f1788248f39d31cc47ad51b2bc corpus

# Changed, missing and extra lines must not pass. The first 100 random cases
# are enough for this. The corpus has much longer ones.
compare fuzz 1 100
refused() {
    result=0
    "$work/reference" compare fuzz 1 100 < "$work/bad" > "$work/report" || result=$?
    test "$result" = 1
    grep -q "$1" "$work/report"
}
sed '50s/^/1/' "$work/lines" > "$work/bad"
refused '^total: 99 agree, 1 disagree$'
sed '$d' "$work/lines" > "$work/bad"
refused '^total: 99 agree, 1 disagree$'
{ cat "$work/lines"; echo 0; } > "$work/bad"
refused 'more lines than cases'
# A cut call is an error of the harness.
dd if="$work/calls" of="$work/bad" bs=1000 count=1 2>/dev/null
result=0
"$work/library" < "$work/bad" > "$work/report" || result=$?
test "$result" = 1
for arguments in '' calls 'calls both' 'compare fuzz 1' 'expected fuzz x 1' 'calls corpus 1'; do
    result=0
    # shellcheck disable=SC2086
    "$work/reference" $arguments > "$work/report" 2>&1 || result=$?
    test "$result" = 2
done
echo "http1 agrees with the reference. Three bad results, a cut call and six argument lists were refused."
