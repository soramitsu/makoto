#!/bin/sh
# Exercise arbitrary-precision literals, signs and type boundaries.
set -eu
seed=$1
checked=$2
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-bigint.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
run() {
    "$1" < "$tmp/input" > "$tmp/out.c"
    "${CC:-cc}" -std=c11 -Werror=return-type "$tmp/out.c" -o "$tmp/out"
    code=0
    "$tmp/out" 2>"$tmp/error" || code=$?
    [ "$code" = "$2" ] || { cat "$tmp/error" >&2; exit 1; }
    if [ "$2" = 101 ]; then grep -q 'Makoto runtime check failed' "$tmp/error"; fi
}
reject() {
    printf '%s\n' "fn main() { $1 }" > "$tmp/input"
    code=0
    "$checked" < "$tmp/input" > "$tmp/out.c" 2>"$tmp/error" || code=$?
    if [ "$code" != 1 ]; then echo "Expected refusal for $1" >&2; exit 1; fi
}
cat > "$tmp/input" <<'MKT'
fn signed(x: BigInt, y: BigInt) {
    let q = x / y;
    let r = x % y;
    assert x == q * y + r;
    if x < 0 { assert r <= 0; }
    if x > 0 { assert r >= 0; }
}
fn main() {
    let x = -0x100000000000000000000000000000000BigInt;
    let y = 340282366920938463463374607431768211456BigUint;
    assert (-x) as BigUint == y;
    assert 0xFBBigUint == 251;
    assert 0b11BigUint + 0o1_2BigUint == 13;
    let mut z: BigInt = x;
    z *= 0xFFBigInt;
    z += 1;
    assert z == 1BigInt + x * 255;
    signed(z, x);
    signed(-z, x);
    signed(z, -x);
    signed(-z, -x);
    assert -19BigInt % 3 == -1;
    assert -19BigInt / 3 == -6;
    assert y * y / 2 > y;
    let mut w = -3BigInt;
    assert w >> 1 == -2;
    assert w >> 4294967295u32 == -1;
    assert 2BigUint >> 4294967295u32 == 0;
    assert 0BigInt << 4294967295u32 == 0;
    assert !w == 2;
    assert (w & 0xFF) == 253;
    assert (w | 2) == -1;
    assert (w ^ -1) == 2;
    w <<= 256;
    assert w == -3BigInt * (y * y) as BigInt;
    w >>= 128;
    assert w == 3BigInt * x;
    w &= -1;
    w |= 1;
    w ^= 3;
    assert w == 3BigInt * x + 2;
    let mut h = 1BigUint << 127;
    h <<= 1;
    assert h == y;
    h ^= 0xFF;
    h &= y;
    h |= 4;
    h >>= 2;
    assert h == (y >> 2) + 1;
}
MKT
run "$seed" 0
run "$checked" 0
reject 'let x: BigInt = 1BigUint;'
reject 'let x: BigUint = 1BigInt;'
reject 'let x: BigUint = -1;'
reject 'let x: u8 = 3BigInt;'
reject 'let x: BigInt = 42u32;'
reject 'let x = 0xBigInt;'
reject 'let x = 0xF_BigUint;'
reject 'let x = 1BigInteger;'
reject 'let x = 1BigInt +% 1;'
reject 'let x = 1BigInt as% u8;'
reject 'let x = !1BigUint;'
reject 'let x = 1BigUint & 1BigInt;'
reject 'let x = 1BigInt >> 1u64;'
for expression in '1BigInt / 0' '1BigUint % 0' '0BigUint - 1' '(-1BigInt) as BigUint' '256BigUint as u8'; do
    printf 'fn main() { let x = %s; }\n' "$expression" > "$tmp/input"
    run "$seed" 101
    run "$checked" 101
done
echo 'Big integers passed signed arithmetic, radix, conversion, refusal and trap controls.'
