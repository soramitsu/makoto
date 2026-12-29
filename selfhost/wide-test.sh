#!/bin/sh
# No host big-integer oracle is needed. Check four radices against the
# exact bit width and verify all the boundaries in compiled programs.
set -eu
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-u128.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$tmp/good" <<'MKT'
const FULL: u128 = 340_282_366_920_938_463_463_374_607_431_768_211_455u128;
const HIGH: u128 = 0x80000000_00000000_00000000_00000000u128;
const LAST: u128 = 340282366920938463463374607431768211455;
fn widen(x: u128) -> u128
    ensures result as int == 18446744073709551616
{
    return x;
}
fn grow(n: usize) -> u128
    ensures result as int == (n as int) * 8
{
    let wide = n as u128;
    return 8 * wide;
}
fn slot(x: u128) -> Option<u128> {
    if x == 0 { return None; }
    return Some(x);
}
fn read(x: u128) -> u128
    ensures result == x
    ensures 0 <= result
    ensures result >= 0
    ensures 0 <= result <= x
{
    match slot(x) {
        Some(n) => { return n; }
        None => { return 0; }
    }
}
fn main() {
    let mut v: u128 = HIGH;
    let inferred = 18446744073709551616;
    assert inferred == widen(0x1_00000000_00000000);
    assert LAST == FULL;
    assert 0o3777777777777777777777777777777777777777777 == LAST;
    assert 0b1_00000000000000000000000000000000_00000000000000000000000000000000 == inferred;
    assert inferred + 3 == 18446744073709551619u128;
    v += 7;
    v -= 6;
    assert v == HIGH + 1;
    assert read(v) == HIGH + 1;
    assert read(0) == 0;
    assert u128::MAX == FULL;
    assert u128::MIN == 0;
    assert 0xffff_ffff_ffff_ffff_ffff_ffff_ffff_ffffu128 == FULL;
    assert 0o3777777777777777777777777777777777777777777u128 == FULL;
    assert 0b11111111111111111111111111111111_11111111111111111111111111111111_11111111111111111111111111111111_11111111111111111111111111111111u128 == FULL;
    assert 1u128 << 127 == HIGH;
    assert 1u128 << 64 == 18446744073709551616u128;
    assert (HIGH >> 127) == 1;
    assert (v ^ HIGH) == 1;
    assert (!0u128) == FULL;
    assert (v & HIGH) == HIGH;
    assert (HIGH | 1) == v;
    assert FULL / v == 1;
    assert FULL % HIGH == HIGH - 1;
    assert FULL +% 1 == 0;
    assert 0u128 -% 1 == FULL;
    assert (HIGH + 3) *% 2 == 6;
    assert v <<% 1 == 2;
    assert (FULL as% u64) == u64::MAX;
    assert (FULL as% i32) == -1i32;
    assert (-1i64) as% u128 == FULL;
    assert grow(usize::MAX) == 147573952589676412920u128;
    assert ((v >> 127) as usize) == 1;
}
MKT
build() {
    "$compiler" < "$tmp/input" > "$tmp/output.c" || { cat "$tmp/input" >&2; exit 1; }
    cc -O2 -std=c11 -Werror=return-type "$tmp/output.c" -o "$tmp/program"
}
for compiler do
    cp "$tmp/good" "$tmp/input"
    build
    "$tmp/program"
    for expression in 'u128::MAX + 1' '0u128 - 1' 'u128::MAX * 2' \
        '1u128 / 0' '1u128 % 0' '1u128 << 128' '1u128 >> 128' \
        'u128::MAX << 1' '1u128 <<% 128' '(-1i64) as u128' \
        'u128::MAX as i64' '18446744073709551616u128 as u64'; do
        printf 'fn main() { let n = %s; }\n' "$expression" > "$tmp/input"
        build
        status=0
        "$tmp/program" > "$tmp/out" 2>&1 || status=$?
        if [ "$status" != 101 ]; then echo "Unexpected result for $expression" >&2;exit 1;fi
    done
    for source in 'const N: u64 = 18446744073709551616; fn main() {}' \
        'fn main() { let n: u64 = 18446744073709551616; }' \
        'fn main() { let a: [u8; 18446744073709551616] = [0; 0]; }' \
        'fn main() { let a: [u8; 1] = [0; 18446744073709551616]; }'; do
        printf '%s\n' "$source" > "$tmp/input"
        status=0
        "$compiler" < "$tmp/input" > "$tmp/out" 2>&1 || status=$?
        if [ "$status" != 1 ]; then echo "Failed to reject $source" >&2;exit 1;fi
    done
    for expression in '340282366920938463463374607431768211456' \
        '256u8' '18446744073709551616 + 1u64' '18446744073709551616u64' \
        '0x1_00000000_00000000_00000000_00000000' \
        '340282366920938463463374607431768211456u128' \
        '0x1_00000000_00000000_00000000_00000000u128' \
        '0o4000000000000000000000000000000000000000000u128' \
        '0b100000000000000000000000000000000_00000000000000000000000000000000_00000000000000000000000000000000_00000000000000000000000000000000u128' \
        '1u128 + 1u64' '1u64 + 1u128' '1u128 << 1u128' '0o8u128' '1_u128' '1u128u64' '1i128u128'; do
        printf 'fn main() { if false { let n: u128 = %s; } }\n' "$expression" > "$tmp/input"
        status=0
        "$compiler" < "$tmp/input" > "$tmp/out" 2>&1 || status=$?
        if [ "$status" != 1 ]; then echo "Failed to reject $expression" >&2;exit 1;fi
    done
done
echo 'Unsigned 128-bit words, four radices, 12 runtime checks and 20 rejections passed.'
