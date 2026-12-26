#!/bin/sh
# Exercise exclusive scalar loans through the original transfer package,
# the locked driver, the standalone compiler and the generated test entry.
set -eu
compiler=${1:?supply the path to the Makoto bootstrap compiler}
package=${2:?supply the path to makoto-package}
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
transfer=$here/../examples/transfer
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-scalar.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM

"$package" lock "$transfer" > "$tmp/transfer.lock"
"$package" locked "$transfer" "$tmp/transfer.lock" > "$tmp/resolved"
{ echo '#io01'; sh "$here/input.sh" "$transfer/src" bank; } > "$tmp/original"
cmp "$tmp/original" "$tmp/resolved"
"$package" build-locked "$transfer" "$tmp/transfer.lock" > "$tmp/transfer.c"
"$compiler" < "$tmp/original" > "$tmp/standalone.c"
cmp "$tmp/standalone.c" "$tmp/transfer.c"
"${CC:-cc}" -std=c11 -O2 -Werror=return-type "$tmp/transfer.c" -o "$tmp/transfer"
"$tmp/transfer" > "$tmp/output"
printf 'true 70 50\nfalse 70 50\nfalse 70 18446744073709551614\n' | cmp - "$tmp/output"
"${CC:-cc}" -std=c11 -O2 -DMAKOTO_TEST "$tmp/transfer.c" -o "$tmp/tests"
"$tmp/tests" > "$tmp/output"
[ ! -s "$tmp/output" ]

# Demonstrate that the test entry actually executes both original tests.
# Corrupt each assertion separately in an isolated copy of the stream.
for assertion in 'a == 1 && b == 2' 'a + b == 100'; do
    sed "s/assert $assertion;/assert false;/" "$tmp/original" > "$tmp/mutated"
    if cmp -s "$tmp/original" "$tmp/mutated"; then exit 1; fi
    "$compiler" < "$tmp/mutated" > "$tmp/mutated.c"
    "${CC:-cc}" -std=c11 -O2 -DMAKOTO_TEST "$tmp/mutated.c" -o "$tmp/mutated-test"
    code=0
    "$tmp/mutated-test" > "$tmp/output" 2> "$tmp/error" || code=$?
    [ "$code" = 101 ] && [ ! -s "$tmp/output" ] || exit 1
done

# Reborrow across two call edges and pass nested expressions over disjoint
# places. Check mutation of every supported scalar width at its boundaries.
"$compiler" > "$tmp/scalar.c" <<'MKT'
fn read(n: u8) -> u8 { return n; }
fn advance(x: &mut u8, y: &mut u32, z: &mut i64, step: u8)
    requires x < u8::MAX && y < u32::MAX && z > i64::MIN
{
    x += step;
    y += 1;
    z -= 1;
}
fn forward(x: &mut u8, y: &mut u32, z: &mut i64) {
    let amount: u8 = 1;
    advance(&mut x, &mut y, &mut z, read(read(amount)));
}
fn update(flag: &mut bool, n: &mut usize, word: &mut u64) -> u64 {
    flag = !flag;
    n += 1;
    word ^= u64::MAX;
    return word;
}
fn main() {
    let mut a: u8 = u8::MAX - 1;
    let mut b: u32 = u32::MAX - 1;
    let mut c: i64 = i64::MIN + 1;
    forward(&mut a, &mut b, &mut c);
    assert a == u8::MAX && b == u32::MAX && c == i64::MIN;
    let mut flag: bool = false;
    let mut n: usize = usize::MIN;
    let mut value: u64 = u64::MIN;
    let saved: u64 = update(&mut flag, &mut n, &mut value);
    assert flag && n == 1 && saved == u64::MAX && value == saved;
    let second: u64 = update(&mut flag, &mut n, &mut value);
    assert !flag && n == 2 && value == 0 && second == 0;
    assert u32::MIN == 0 && usize::MAX == 18446744073709551615;
    assert i64::MAX == 9223372036854775807;
}
MKT
"${CC:-cc}" -std=c11 -O2 -Werror=return-type "$tmp/scalar.c" -o "$tmp/scalar"
"$tmp/scalar"

reject() {
    code=0
    printf '%s\n' "$2" | "$compiler" > "$tmp/bad.c" 2> "$tmp/error" || code=$?
    if [ "$code" != 1 ]; then
        printf 'Expected scalar refusal for %s, got status %s\n' "$1" "$code" >&2
        exit 1
    fi
}
reject alias 'fn f(a: &mut u8, b: &mut u8) {} fn main() { let mut x: u8 = 1; f(&mut x, &mut x); }'
reject alias-reborrow 'fn pair(a: &mut u8, b: &mut u8) {} fn f(v: &mut u8) { pair(&mut v, &mut v); } fn main() {}'
reject read-after-loan 'fn f(a: &mut u8, b: u8) {} fn main() { let mut x: u8 = 1; f(&mut x, x); }'
reject read-before-loan 'fn f(a: u8, b: &mut u8) {} fn main() { let mut x: u8 = 1; f(x, &mut x); }'
reject nested-read 'fn read(n: u8) -> u8 { return n; } fn f(a: &mut u8, b: u8) {} fn main() { let mut x: u8 = 1; f(&mut x, read(read(x))); }'
reject nested-write 'fn bump(n: &mut u8) -> u8 { n += 1; return n; } fn f(a: &mut u8, b: u8) {} fn main() { let mut x: u8 = 1; f(&mut x, bump(&mut x)); }'
reject immutable 'fn f(a: &mut u8) {} fn main() { let x: u8 = 1; f(&mut x); }'
reject wrong-type 'fn f(a: &mut u8) {} fn main() { let mut x: u32 = 1; f(&mut x); }'
reject wrong-reborrow 'fn f(a: &mut u64) {} fn g(n: &mut i64) { f(&mut n); } fn main() {}'
reject no-loan 'fn f(a: &mut u8) {} fn main() { let mut x: u8 = 1; f(x); }'
reject shared 'fn f(a: &mut u8) {} fn main() { let mut x: u8 = 1; f(&x); }'
reject wrong-parameter 'fn f(a: u8) {} fn main() { let mut x: u8 = 1; f(&mut x); }'
reject constant 'fn f(a: &mut u8) {} fn main() { f(&mut u8::MAX); }'
reject wrong-width 'fn main() { let x: u64 = u32::MAX; }'
reject unknown-limit 'fn main() { let x: u64 = u64::UNKNOWN; }'

# A write through a loan must enforce the referent's arithmetic width.
"$compiler" > "$tmp/overflow.c" <<'MKT'
fn bump(x: &mut u8) { x += 1; }
fn pass(n: &mut u8) { bump(&mut n); }
fn main() { let mut n: u8 = u8::MAX; pass(&mut n); }
MKT
"${CC:-cc}" -std=c11 -O2 "$tmp/overflow.c" -o "$tmp/overflow"
code=0
"$tmp/overflow" 2> "$tmp/error" || code=$?
[ "$code" = 101 ]
echo 'Locked transfer, original tests, scalar reborrows and loan refusals passed'
