#!/bin/sh
# Candidate pins are only useful after independent comparison. These
# references come from the ordered source inventories of pinned fixtures.
set -eu
derive=$1
driver=$2
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
pins=$here/source-pinned
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-inventory.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
export LC_ALL=C
reject() {
    code=$1
    shift
    rc=0
    "$derive" "$@" > "$work/out" 2> "$work/err" || rc=$?
    if [ "$rc" != "$code" ] || [ -s "$work/out" ]; then
        echo "Expected exit $code and empty output for $*, got $rc" >&2
        exit 1
    fi
}
compare() {
    cmd=source-$1-candidate-v$2
    pkg=$3
    pin=$4
    "$driver" lock "$pkg" > "$work/lock"
    "$derive" "$cmd" "$pkg" "$work/lock" > "$work/candidate"
    cmp "$work/candidate" "$pin"
    reject 2 "$cmd" "$pkg" "$work/lock" --build
    reject 1 "$cmd" "$pkg" "$pin"
    { cat "$work/lock"; printf '\n'; } > "$work/extra"
    reject 1 "$cmd" "$pkg" "$work/extra"
}
fixture=$here/maintainer/complete-replay
compare groups 1 "$fixture/package" "$fixture/source.stream"
"$derive" verify-locked-v1 "$pkg" "$work/lock" "$work/candidate" --build > "$work/verified.c"
"$driver" build-locked "$pkg" "$work/lock" > "$work/locked.c"
cmp "$work/verified.c" "$work/locked.c"
cp -R "$pkg" "$work/false"
sed 's/result >= pos/result < pos/' "$pkg/src/window.spec.mkt" > "$work/false/src/window.spec.mkt"
reject 1 "$cmd" "$work/false" "$work/lock"
"$driver" lock "$work/false" > "$work/new"
reject 1 "$cmd" "$work/false" "$work/new"

compare archive 1 "$pins/aead" "$pins/aead.pin"
compare archive 2 "$pins/adler2" "$pins/adler2.pin"
compare archive 11 "$pins/adler2" "$pins/adler2-v11.pin"
compare archive 13 "$pins/arrayvec" "$pins/ports/arrayvec.pin"
for invalid in 0 013 1000; do
    reject 2 "source-archive-candidate-v$invalid" "$pkg" "$work/lock"
done
cp -R "$pkg" "$work/array"
sed 's/kept == 2/kept == 1/' "$pkg/src/arrayvec.mkt" > "$work/array/src/arrayvec.mkt"
reject 1 "$cmd" "$work/array" "$work/lock"
"$driver" lock "$work/array" > "$work/new"
reject 3 "$cmd" "$work/array" "$work/new"
grep -Fxq 'open arrayvec::capacity_and_initialized_prefix#s23.assert.1' "$work/err"

compare model 1 "$pins/model_sample" "$pins/model_sample.pin"
cp -R "$pkg" "$work/model"
sed 's/let want = \[1u8, 2\];/let want = [1u8, 3];/' "$pkg/src/model_sample.mkt" > "$work/model/src/model_sample.mkt"
reject 1 "$cmd" "$work/model" "$work/lock"
"$driver" lock "$work/model" > "$work/new"
reject 3 "$cmd" "$work/model" "$work/new"
compare model 2 "$pins/zeroize" "$pins/zeroize.pin"
echo 'Matched seven independently pinned statement inventories and refused altered sources, locks and false claims.'
