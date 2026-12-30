#!/bin/sh
# Compile each pinned source closure twice, including every companion.
set -eu
compiler=$1
package=$2
checked=$3
catalog=${4:-}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-extended.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM

fail() { printf 'extended regression failed (%s)\n' "$1" >&2; exit 1; }
build() {
    "$1" < "$2" > "$tmp/test.c" || fail "$2"
    cc -std=c11 -O0 -Werror=return-type -DMAKOTO_TEST "$tmp/test.c" -o "$tmp/test"
}
exercise() {
    for tool in "$compiler" "$checked"; do
        build "$tool" "$1"
        "$tmp/test" || fail "$1"
    done
}
trap_check() {
    build "$checked" "$tmp/changed"
    status=0
    "$tmp/test" > "$tmp/log" 2>&1 || status=$?
    [ "$status" -eq 101 ] || fail "$1 expected trap"
}
mutate() {
    sed "$2" "$tmp/byteorder.input" > "$tmp/changed"
    if cmp -s "$tmp/changed" "$tmp/byteorder.input"; then fail "$1 missing mutation"; fi
    trap_check "$1"
}

library() {
    printf 'makoto-seed/1 sha256:%s\n' "$3" > "$tmp/pin"
    "$package" locked "$catalog/$1" "$tmp/pin" > "$tmp/$1.input"
    count=$(grep -c '^#\[test\]' "$tmp/$1.input" || :)
    [ "$count" -eq "$2" ] || fail "$1 test count"
    exercise "$tmp/$1.input"
}
# The cold kit runs the language cases. The maintainer run supplies
# the additional source catalog with the upstream library manifests.
if [ "$#" = 4 ]; then
    library num_bigint 4 aa73bf2cae1118ae8dbdcb537366991c128e155f0b7e256fb2c2ced1fe5d7e6e
    library byteorder 2 204d0dee7b781007e0e58d6294d63918a7296b72c4c1292699dcda8a7f84c8e7
    library subtle 2 27a26495e15fa0e85f7cf87164a2bed709481967ecc8c5207ac84ff90ddf2aa7
    library ctr 0 d106db939caa644115f6c26fe78b0c049fce8337eff7d0aad0da709d86688a53
    library http 2 bc907b4a6ba7778f022eb6d538d4c4ee1a66af331928e6ea41b4e2218e414b5c
    library httparse 5 51b7434ca842dc3c55f47b11725c528debe3cb95cc0a08d3ad892cfd51c057d6

    # The library has no test functions. Replace the generated empty driver
    # only, preserving both source streams. Check carry and 32-bit rollover.
    cat > "$tmp/counters" <<'MK'
fn main() {
    let a = [1u8,2,3,4,5,6,7,8,9,10,11,12,255,255,255,254];
    let same = ctr32_be::block_at(&a, 0);
    let next = ctr32_be::block_at(&a, 1);
    let wrapped = ctr32_be::block_at(&a, 0x01020306);
    assert a == same;
    assert next == [1u8,2,3,4,5,6,7,8,9,10,11,12,255,255,255,255];
    assert wrapped == [1u8,2,3,4,5,6,7,8,9,10,11,12,1,2,3,4];
}
MK
    sed -e "/^fn main() {}$/r $tmp/counters" -e '/^fn main() {}$/d' "$tmp/ctr.input" > "$tmp/counter-program"
    grep -q '^    assert wrapped ==' "$tmp/counter-program" || fail 'counter driver'
    exercise "$tmp/counter-program"

    # Each change falsifies a distinct executed postcondition or model.
    mutate read-model 's/n == unsigned(data/n != unsigned(data/'
    mutate sign-model 's/value - modulus(width)/value + modulus(width)/'
    mutate fallback 's/!result ==> out == old(out)/!result ==> out != old(out)/'
    mutate preserved 's/before\[i\] == after\[i\]/before[i] != after[i]/'
    echo 'Six pinned packages passed 15 tests with transitive repeats, counter vectors and four contract mutations.'
fi

cat > "$tmp/direct" <<'MK'
#[derive(Copy)]
pub enum Band { Low, High }
#[derive(Copy)]
pub enum Sample { Low(u8, u8) }
#[derive(Copy)]
struct Pair { active: bool, value: u32 }
fn classify(n: u8) -> Option<Band> {
    Some(match n { 1 => Band::Low, 0xffu8 => Band::High, _ => Band::Low })
}
fn bytes(n: u8) -> Option<[u8; 2]> {
    if n == 0 { return None; }
    let mut a: [u8; 2] = [n, 5u8];
    let copy: Option<[u8; 2]> = Some(a);
    a[0] = 0;
    copy
}
fn main() {
    assert 255u8 +% 1 == 0;
    assert 0u8 -% 1 == 255;
    assert 65535u16 *% 65535 == 1;
    assert 255u8 <<% 7 == 128;
    assert 0xffffffffffffffffu64 +% 1 == 0;
    assert 2147483647i32 +% 1 == -2147483648i32;
    assert -9223372036854775808i64 -% 1 == 9223372036854775807i64;
    assert -2147483648i32 *% -1 == i32::MIN;
    assert -3i64 >> 1 == -2;
    assert -1i32 << 31 == i32::MIN;
    assert -1i64 <<% 63 == i64::MIN;
    assert 0xffffffffu32 as% i32 == -1;
    assert 0xffffffffffffffffu64 as% i64 == -1;
    assert (-1i64) as% u8 == 255;
    let c = classify(255);
    let mut value = Band::Low;
    value = match c { Some(x) => x, None => Band::Low };
    assert value == Band::High;
    let sample = Sample::Low(1, 255);
    match sample {
        Sample::Low(a, b) => { assert a == 1 && b == 255; }
    }
    let row = Pair { value: 4, active: true };
    assert row.active && row.value == 4;
    let pair = bytes(8);
    assert pair == Some([8u8, 5]) && pair != None;
    match pair {
        Some(a) => { assert a[1] == 5; }
        None => { assert false; }
    }
    let pair = bytes(0);
    assert pair == None;
    let pair = 1u8;
    let pair = pair + 1;
    assert pair == 2;
}
MK
exercise "$tmp/direct"

must_trap() {
    printf 'fn main() { let x: %s = %s; }\n' "$2" "$3" > "$tmp/changed"
    trap_check "$1"
}
must_trap wrapping-shift u8 '255u8 <<% 8'
must_trap wrapping-shift-signed i32 '1i32 <<% 32'
must_trap shift-signed i64 '1i64 << 63'
must_trap shift-right-negative i32 '-1i32 >> 32'
must_trap checked-add i32 '2147483647i32 + 1'
must_trap checked-cast u8 '256u32 as u8'

reject() {
    for tool in "$compiler" "$checked"; do
        status=0
        printf '%s\n' "$2" | "$tool" > "$tmp/bad.c" 2> "$tmp/err" || status=$?
        [ "$status" -eq 1 ] || fail "$1 expected rejection"
    done
}
reject positive32 'fn main() { let x = 2147483648i32; }'
reject positive64 'fn main() { let x = 9223372036854775808i64; }'
reject negative32 'fn main() { let x = -2147483649i32; }'
reject negative64 'fn main() { let x = -9223372036854775809i64; }'
reject bad-suffix 'fn main() { let x = 10i48; }'
reject wrong-width 'fn main() { let x: i32 = -1i64; }'
reject mixed-add 'fn main() { let x: u8 = 1u8 +% 1u16; }'
reject mixed-shift 'fn main() { let x: u8 = 1u8 <<% 1u64; }'
reject bad-cast 'fn main() { let x: bool = 1u8 as% bool; }'
reject duplicate 'fn f(x: u8) -> Option<u8> { Some(match x { 1 => 2, 0x01 => 3, _ => 4 }) } fn main() {}'
reject non-final 'fn f(x: u8) -> Option<u8> { Some(match x { _ => 2, 1 => 3 }) } fn main() {}'
reject not-total 'fn f(x: u8) -> Option<u8> { Some(match x { 1 => 2 }) } fn main() {}'
reject out-of-range 'fn f(x: u8) -> Option<u8> { Some(match x { 256 => 2, _ => 3 }) } fn main() {}'
reject bad-arm 'fn f(x: u8) -> Option<u8> { Some(match x { 1 => 2, _ => true }) } fn main() {}'
reject wrong-size 'fn f() -> Option<[u8;2]> { Some([1u8]) } fn main() {}'
reject bad-payload 'fn f() -> Option<[u8;2]> { Some([1u16,2]) } fn main() {}'
reject bad-equality 'fn main() { let x: Option<[u8;2]> = None; assert x == Some([1u8]); }'
reject unsupported-derive '#[derive(Clone)] pub enum Band { Low } fn main() {}'
reject missing-payload '#[derive(Copy)] pub enum Band { Low(u8,u8) } fn main() { let x = Band::Low(1); }'
reject extra-payload '#[derive(Copy)] pub enum Band { Low(u8,u8) } fn main() { let x = Band::Low(1, 2, 3); }'
reject swapped-payload '#[derive(Copy)] pub enum Band { Low(bool,u8) } fn main() { let x = Band::Low(1u8, true); }'
reject missing-field '#[derive(Copy)] struct X { a:u8, b:u8 } fn main() { let x = X { b:1 }; }'
reject duplicate-field '#[derive(Copy)] struct X { a:u8, b:u8 } fn main() { let x = X { b:1, b:2 }; }'
reject immutable-assignment 'fn main() { let x = 0u8; let a = Some(1u8); x = match a { Some(v) => v, None => 2 }; }'
reject wrong-assignment 'fn main() { let mut x = 0u8; let a = Some(1u8); x = match a { Some(v) => v, None => true }; }'
reject mutable-shadow 'fn main() { let mut x = 0u8; let x = 0u8; }'
echo 'Makoto word operations, option arrays, tuple variants, six arithmetic traps and 26 rejection controls passed.'
