#!/bin/sh
# The minimum has one more bit of magnitude than the maximum.
set -eu
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-signed-wide.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$tmp/good" <<'MKT'
const LO: i128 = -170141183460469231731687303715884105728i128;
const HI: i128 = 0x7fff_ffff_ffff_ffff_ffff_ffff_ffff_ffff;
fn sign(x: i128) -> i128
    ensures result == x
    ensures -(result as int) + x as int == 0
    ensures (x as int) as i128 == x
{
    return x;
}
fn from_u64(v: u64) -> Option<i128> {
    return Some(-1 - (v as i128));
}
fn unwrap(n: Option<i128>) -> i128 {
    match n {
        Some(v) => { return v; }
        None => { return 0; }
    }
}
fn lift(v: i128) -> Result<i128, u8> {
    return Ok(v);
}
fn forward(v: i128) -> i128 {
    match lift(v) {
        Ok(n) => { return n; }
        Err(e) => { return 0; }
    }
}
fn classify(v: i128) -> u8 {
    match v {
        -170141183460469231731687303715884105728 => 1,
        170141183460469231731687303715884105727 => 2,
        -1 => 3,
        _ => 4,
    }
}
fn main() {
    assert LO == i128::MIN;
    assert HI == i128::MAX;
    let mut high: i128 = HI;
    high -= 1;
    high += 1;
    let low = -0x80000000000000000000000000000000i128;
    assert sign(high) == HI;
    assert sign(low) == LO;
    assert forward(LO) == LO;
    assert forward(HI) == HI;
    assert unwrap(from_u64(u64::MAX)) == -18446744073709551616i128;
    assert unwrap(None) == 0;
    assert (-1i128 << 127) == LO;
    assert (LO >> 126) == -2;
    assert ((-3i128) >> 1) == -2;
    assert (LO as% u128) == (1u128 << 127);
    assert (u128::MAX as% i128) == -1;
    assert (LO as% i64) == 0;
    assert ((-123i64) as i128) == -123;
    assert (HI as u128) == (u128::MAX >> 1);
    assert (HI +% 1) == LO;
    assert (LO -% 1) == HI;
    assert (LO *% 2) == 0;
    assert (1i128 <<% 127) == LO;
    assert -(HI) == LO + 1;
    assert (-7i128 / 3) == -2;
    assert (-7i128 % 3) == -1;
    assert classify(LO) == 1;
    assert classify(HI) == 2;
    assert classify(-1) == 3;
    assert classify(0) == 4;
}
MKT
build() {
    "$compiler" < "$tmp/input" > "$tmp/program.c"
    cc -std=c11 -O2 -Werror=return-type "$tmp/program.c" -o "$tmp/program"
}
for compiler do
    cp "$tmp/good" "$tmp/input"
    build
    "$tmp/program"
    for expr in 'i128::MAX + 1' 'i128::MIN - 1' 'i128::MAX * 2' \
        '-i128::MIN' 'i128::MIN / (-1)' 'i128::MIN % (-1)' '1i128 / 0' \
        '1i128 % 0' '1i128 << 127' '1i128 >> 128' '1i128 <<% 128' \
        'u128::MAX as i128' '(-1i128) as u128' 'i128::MAX as i64' 'i128::MIN as i32'; do
        printf 'fn main() { let n = %s; }\n' "$expr" > "$tmp/input"
        build
        rc=0
        "$tmp/program" > "$tmp/log" 2>&1 || rc=$?
        if [ "$rc" != 101 ]; then echo "Expected a trap for $expr" >&2; exit 1; fi
    done
    while IFS= read -r source; do
        printf '%s\n' "$source" > "$tmp/input"
        rc=0
        "$compiler" < "$tmp/input" > "$tmp/bad" 2> "$tmp/log" || rc=$?
        if [ "$rc" != 1 ]; then echo "Expected refusal for $source" >&2; exit 1; fi
    done <<'MKT'
fn main() { let n = 170141183460469231731687303715884105728i128; }
fn main() { let n = -170141183460469231731687303715884105729i128; }
fn main() { let n: i128 = 170141183460469231731687303715884105728; }
fn main() { let n: i128 = -170141183460469231731687303715884105729; }
fn main() { let n: i128 = 9u128; }
fn main() { let n = 1i128 + 1u128; }
fn main() { let n = 1i128 + 1i64; }
fn main() { let n = 1i128 << 1i128; }
fn main() { let n: i128 = -1u128; }
fn main() { let n: u64 = 1i128; }
const N: i128 = 170141183460469231731687303715884105728; fn main() {}
const N: i128 = -170141183460469231731687303715884105729; fn main() {}
fn f(x: i128) -> u8 { match x { -0 => 1, 0i128 => 2, _ => 0 } } fn main() {}
fn f(x: i128) -> u8 { match x { -1 => 1, -0x1i128 => 2, _ => 0 } } fn main() {}
MKT
done
echo 'Signed 128-bit values passed with 15 runtime traps and 14 translation refusals.'
