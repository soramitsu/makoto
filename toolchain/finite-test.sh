#!/bin/sh
# Division and magnitude of binary64 locals use the arithmetic of std/binary64.mkt.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-finite.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
real=$here/learn/real.mkt
test "$(grep -c '^fn number(' "$real")" = 1
test "$(grep -c '^pub fn abs(' "$real")" = 1
{
    cat "$here/../std/binary64.mkt"
    echo
    sed -n '/^fn number(/,/^}/p; /^pub fn abs(/p' "$real"
    echo
    cat "$here/runtime/finite.mkt"
} > "$tmp/finite"
grep '^        if !magnitude_runtime(b"// Finite IEEE 754' "$here/src/compiler.mkt" > "$tmp/embedded"
# A user function can share both the name and the offset of a checked helper.
offset=$(grep -b '^fn finite(' "$tmp/finite" | cut -d: -f1)
{
    printf '//%*s\n' "$((offset - 3))" ''
    sed '/^\/\//d' "$here/tests/finite-offset.mkt"
} > "$tmp/finite-offset.mkt"
test "$(grep -b '^fn finite(' "$tmp/finite-offset.mkt" | cut -d: -f1)" = "$offset"
cp "$here/tests/finite.mkt" "$here/tests/finite-scaling.mkt" "$tmp/"
build() {
    "$compiler" < "$1" > "$tmp/result.c"
    "${CC:-cc}" -std=c11 -O0 -Werror=return-type "$tmp/result.c" -o "$tmp/test"
}
for compiler do
    build "$here/runtime/source.mkt"
    "$tmp/test" < "$tmp/finite" > "$tmp/line"
    cmp "$tmp/line" "$tmp/embedded"
    for name in finite finite-offset finite-scaling; do
        build "$tmp/$name.mkt"
        "$tmp/test" > "$tmp/out" 2> "$tmp/log"
        test ! -s "$tmp/log"
        if [ -e "$here/tests/$name.out" ]; then
            cmp "$here/tests/$name.out" "$tmp/out"
        else
            test ! -s "$tmp/out"
        fi
    done
    # One complete program on each line. The compiler must refuse them all.
    count=0
    while IFS= read -r line; do
        printf '%s\n' "$line" > "$tmp/bad"
        rc=0
        "$compiler" < "$tmp/bad" > "$tmp/unused" 2> "$tmp/log" || rc=$?
        if [ "$rc" != 1 ]; then
            printf 'Expected a refusal, got %d: %s\n' "$rc" "$line" >&2
            exit 1
        fi
        count=$((count + 1))
    done < "$here/tests/finite-refusals.txt"
    test "$count" = 52
done
echo 'Finite division, magnitude and embedded arithmetic passed.'
