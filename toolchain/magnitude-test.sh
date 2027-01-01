#!/bin/sh
# Reproduce the input to the arithmetic translation, then execute it.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-magnitude.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
build() {
    "$compiler" < "$1" > "$tmp/result.c"
    "${CC:-cc}" -std=c11 -Werror=return-type "$tmp/result.c" -o "$tmp/test"
}
for compiler do
    build "$here/runtime/source.mkt"
    "$tmp/test" < "$here/runtime/magnitude.mkt" > "$tmp/line"
    grep '^        if !magnitude_runtime(b"// Magnitudes' "$here/src/compiler.mkt" > "$tmp/embedded"
    cmp "$tmp/line" "$tmp/embedded"
    "$tmp/test" < "$here/runtime/lookup.mkt" > "$tmp/line"
    grep '^        if !magnitude_runtime(b"// Search a byte snapshot' "$here/src/compiler.mkt" > "$tmp/embedded"
    cmp "$tmp/line" "$tmp/embedded"
    build "$here/tests/magnitude.mkt"
    "$tmp/test"
    # The compiler reserves the names of its own runtime.
    { sed 's/zmag_/mag_/g; /^fn main() {}$/d' "$here/runtime/magnitude.mkt"; cat "$here/tests/magnitude_division.mkt"; } > "$tmp/division.mkt"
    build "$tmp/division.mkt"
    "$tmp/test"
    # A division that never adds the divisor back fails some of these cases.
    sed 's/if (high >> 32) != 0 { return false; }/if (high >> 32) <= 1 { return false; }/' "$tmp/division.mkt" > "$tmp/wrong.mkt"
    if cmp -s "$tmp/division.mkt" "$tmp/wrong.mkt"; then echo 'The control changes nothing.' >&2; exit 1; fi
    build "$tmp/wrong.mkt"
    rc=0
    "$tmp/test" 2> "$tmp/log" || rc=$?
    [ "$rc" = 101 ] || { echo 'A wrong division passed.' >&2; exit 1; }
    for bad in '340282366920938463463374607431768211456u128' \
        '0x1_00000000_00000000_00000000_00000000u128' \
        '170141183460469231731687303715884105728i128' \
        '340282366920938463463374607431768211456'
    do
        printf 'fn main() { let n: u128 = %s; }\n' "$bad" > "$tmp/invalid"
        rc=0
        "$compiler" < "$tmp/invalid" > "$tmp/bad.c" 2> "$tmp/log" || rc=$?
        [ "$rc" = 1 ] || exit 1
    done
    for claim in 'n as int + 1 == 0' 'n as int * n as int == 1' \
        '(n as int + 1) as u128 == 0' \
        '((n as int + 1) * (n as int + 1)) as i128 == 0' \
        '1 / ((n as int + 1) - (n as int + 1)) == 0' \
        '1 % ((n as int + 1) - (n as int + 1)) == 0'
    do
        cat > "$tmp/false" <<MKT
fn probe(n: u128)
    ensures $claim
{}
fn main() { probe(u128::MAX); }
MKT
        build "$tmp/false"
        rc=0
        "$tmp/test" 2> "$tmp/log" || rc=$?
        [ "$rc" = 101 ] && grep -q 'Makoto runtime check failed' "$tmp/log" || exit 1
    done
done
echo 'Makoto magnitude source, carries, division, checked conversions and refusal controls passed.'
