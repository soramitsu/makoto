#!/bin/sh
# Exercise mathematical integers across both sides of the sign bit.
set -eu
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-integers.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$tmp/good" <<'MKT'
fn check_full(a: u128, b: u128, data: &[u8]) -> u128
    ensures result as int == 340282366920938463463374607431768211455
    ensures result as int == a as int + b as int
    ensures result as int * 2 > 0
    ensures -(result as int) < -(a as int) < 0
    ensures -(-(result as int)) == result
    ensures -(result as int) + result as int == 0
    ensures -(result as int) * 0 == 0
    ensures (result as int) as u128 == result
    ensures (-(result as int)) as% u128 == 1
    ensures (-(result as int)) as% u8 == 1
    ensures (-(a as int) / 3) * 3 + (-(a as int) % 3) == -(a as int)
    ensures -(a as int) / (-3) == (a as int / 3) + 1
    ensures -(a as int) % 3 == 1
    ensures -(a as int) % (-3) == 1
    ensures a as int % (-3) == 2
    ensures -(a as int) / (-1) == a
    ensures data[result as int - a as int - b as int] == 9
{
    return a + b;
}
fn main() {
    let data: [u8; 1] = [9];
    assert check_full(1u128 << 127, u128::MAX >> 1, &data) == u128::MAX;
}
MKT
build() {
    "$compiler" < "$tmp/input" > "$tmp/test.c"
    cc -std=c11 -O2 -Werror=return-type "$tmp/test.c" -o "$tmp/test"
}
for compiler do
    cp "$tmp/good" "$tmp/input"
    build
    "$tmp/test"
    while IFS= read -r claim; do
        cat > "$tmp/input" <<MKT
fn checked(n: u128, data: &[u8]) -> u128
    ensures $claim
{
    return n;
}
fn main() {
    let data: [u8; 1] = [1];
    let v = checked(u128::MAX, &data);
}
MKT
        build
        code=0
        "$tmp/test" > "$tmp/out" 2>&1 || code=$?
        if [ "$code" != 101 ]; then
            printf 'Expected a runtime check failure for %s, got %s\n' "$claim" "$code" >&2
            exit 1
        fi
    done <<'MKT'
n as int + 1 == 0
-(n as int) - 1 == 0
(n as int * 2) as u128 > 0
n as int / 0 == 0
n as int % 0 == 0
(n as int) as i64 == -1
(n as int) as u64 > 0
(-(n as int)) as u128 == 1
data[-(n as int)] == 1
data[n as int] == 1
-(n as int) == 1
n as int < 0
MKT
done
echo 'Signed specification arithmetic passed with 12 runtime refusals.'
