#!/bin/sh
# Every accepted separator occurs between two digits of the active radix.
set -eu
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-numbers.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$tmp/numbers" <<'MKT'
const LIMIT: usize = 67_108_864;
fn main() {
    assert LIMIT == 0x0400_0000usize;
    assert 0o7_5_5u16 == 493;
    assert 0o1_777_777_777_777_777_777_777u64 == u64::MAX;
    assert 0b1111_0000u8 == 0xf_0u8;
    assert 0x7fff_ffffi32 == 2_147_483_647i32;
    assert -9_223_372_036_854_775_808i64 == i64::MIN;
    assert 18_446_744_073_709_551_615u64 == 0xffff_ffff_ffff_ffffu64;
}
MKT
for compiler do
    "$compiler" < "$tmp/numbers" > "$tmp/numbers.c"
    cc -O0 -std=c11 -Werror=return-type "$tmp/numbers.c" -o "$tmp/numbers-test"
    "$tmp/numbers-test"
    for token in '0x_1' '0b1_2' '0b1__0' '0o8' '0o' '0o_7' '0o7_' '0o7_u8' '0o7__1' \
        '0o2_000_000_000_000_000_000_000u64' '18_446_744_073_709_551_616u64' \
        '0x1_ffff_ffff_ffff_ffff' '1_u8' '1__0' '1_' '1_000x' '0X1' '1u128' '1i128'; do
        printf 'fn main() { if false { let n: u64 = %s; } }\n' "$token" > "$tmp/wrong"
        status=0
        "$compiler" < "$tmp/wrong" > "$tmp/unused" 2> "$tmp/log" || status=$?
        if [ "$status" != 1 ]; then
            printf 'Expected rejection for %s, got %d\n' "$token" "$status" >&2
            exit 1
        fi
    done
done
echo 'Radix, digit separator, suffix and overflow controls passed.'

# The decimal lexer and exact converter are also Makoto modules.
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
mkdir "$tmp/decimal"
for unit in lex number; do
    cp "$here/src/$unit.mkt" "$here/src/$unit.spec.mkt" "$tmp/decimal/"
done
for name in decimal-tokens decimal-bits; do
    cp "$here/tests/$name.mkt" "$tmp/decimal/main.mkt"
    sh "$here/input.sh" "$tmp/decimal" lex number >"$tmp/$name"
done
# Text-dependent refusals of the type readers have no closed contract.
mkdir "$tmp/shapes"
for unit in scan modules symbols tokens number emit lex; do
    cp "$here/src/$unit.mkt" "$here/src/$unit.spec.mkt" "$tmp/shapes/"
done
cp "$here/tests/compiler-shapes.mkt" "$tmp/shapes/main.mkt"
sh "$here/input.sh" "$tmp/shapes" scan modules symbols tokens number emit lex >"$tmp/compiler-shapes"
cp "$here/tests/decimal-returns.mkt" "$tmp/decimal-returns"
cp "$here/tests/decimal-locals.mkt" "$tmp/decimal-locals"
for compiler do
    for name in decimal-tokens decimal-bits compiler-shapes decimal-returns decimal-locals; do
        "$compiler" <"$tmp/$name" >"$tmp/example.c"
        "${CC:-cc}" -std=c11 -Werror=return-type -O0 "$tmp/example.c" -o "$tmp/example"
        "$tmp/example" >"$tmp/out" 2>"$tmp/diag"
        test ! -s "$tmp/out" && test ! -s "$tmp/diag" || exit 1
    done
    for literal in '1.0e' '1_.1' '1.0e-2_' '1.0f64a' '1.7976931348623159e308' '-1e9999'; do
        printf 'fn value() -> f64 { %s } fn main() {}\n' "$literal" >"$tmp/bad"
        rc=0
        "$compiler" <"$tmp/bad" >"$tmp/unused" 2>"$tmp/diag" || rc=$?
        if [ "$rc" != 1 ]; then
            printf 'Expected rejection for %s, got %d\n' "$literal" "$rc" >&2
            exit 1
        fi
    done
done
echo 'Decimal spelling, exact binary64 words, signed zero and overflow controls passed.'
