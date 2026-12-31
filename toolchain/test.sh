#!/bin/sh
# Usage: sh toolchain/test.sh path/to/compiler
# Run the emitted programs, check the compiler's own refusals, and distinguish
# generated runtime checks (101) from compiler errors and host process failures.
set -eu
compiler=${1:?supply the path to the Makoto bootstrap compiler}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-tests.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM

fail() {
    printf '%s failed: %s\n' "$case_name" "$1" >&2
    tail -c 1024 "$tmp/main.mkt" >&2
    exit 1
}

compile() {
    case_name=$1
    cat > "$tmp/main.mkt"
    "$compiler" < "$tmp/main.mkt" > "$tmp/main.c" || fail 'source rejected'
    "${CC:-cc}" -std=c11 -O2 "$tmp/main.c" -o "$tmp/program" || fail 'invalid C'
}

run() {
    printf '%b' "$1" > "$tmp/input"
    printf '%b' "$2" > "$tmp/expected"
    status=0
    "$tmp/program" < "$tmp/input" > "$tmp/output" || status=$?
    [ "$status" -eq "${3:-0}" ] || fail "unexpected status $status"
    cmp "$tmp/expected" "$tmp/output" || fail 'different stdout'
}

reject() {
    case_name=$1
    printf '%s\n' "$2" > "$tmp/main.mkt"
    status=0
    "$compiler" < "$tmp/main.mkt" > "$tmp/main.c" 2> "$tmp/error" || status=$?
    [ "$status" -ne 0 ] || fail 'accepted invalid source'
    [ "$status" -lt 100 ] || fail "compiler faulted with status $status"
}

fault() {
    compile "$1" <<MKT
fn main() uses io { $2 }
${3:-}
MKT
    status=0
    "$tmp/program" < /dev/null > "$tmp/output" 2> "$tmp/error" || status=$?
    [ "$status" -eq 101 ] || fail "expected runtime check, got status $status"
    [ ! -s "$tmp/output" ] || fail 'unexpected output before runtime check'
}

compile expressions <<'MKT'
// A comment with a bad token $, a quote " and an unbalanced brace {
fn main() -> u8 uses io {
    /* outer /* nested */ still a comment */
    let n: u32 = 24u32 / 3 / 2 + 3u32 * 4 - 5;
    if n == 11 {
        let x: u64 = n as u64;
        print_uint(x);
    } else {
        return 1;
    }
    print_str(" /* */ \"quote\" \\");
    println();
    print_uint(18446744073709551615u64);
    return 7;
}
MKT
run '' '11 /* */ "quote" \\\n18446744073709551615' 7

compile calls <<'MKT'
fn main() uses io {
    let ordered: bool = before(mark(1), mark(2));
    print_bool(ordered);
    if false && before(mark(3), mark(4)) { print_str("unexpected"); }
    if true || before(mark(5), mark(6)) { print_bytes(b"!"); }
}
fn before(a: u8, b: u8) -> bool { return a < b; }
fn mark(v: u8) -> u8 uses io {
    print_uint(v as u64);
    return v;
}
MKT
run '' '12true!'

compile slices <<'MKT'
fn main() uses io {
    let mut data: [u8; 4] = [0; 4];
    let mut i: usize = 0;
    while i < data.len()
        invariant i <= data.len()
        decreases data.len() - i
    {
        data[i] = (65usize + i) as u8;
        i = i + 1;
    }
    assert i == 4;
    display(&data[1..3]);
    display(&data[4..4]);
    print_uint(data[3] as u64);
}
fn display(s: &[u8]) uses io {
    print_bytes(&s[0..s.len()]);
}
MKT
run '' 'BC68'

compile input <<'MKT'
partial fn main() uses io {
    match read_byte() {
        Some(byte) => { print_uint(byte as u64); },
        None => { print_str("eof"); },
    }
}
MKT
run '' 'eof'
run '\0000' '0'
run '\0377' '255'

compile vector <<'MKT'
fn main() -> u8 uses io, alloc {
    let mut v: Vec<u8> = vec_new();
    let ok: bool = vec_try_reserve(&mut v, 1);
    if !ok { return 1; }
    vec_push(&mut v, 65);
    if !vec_try_reserve(&mut v, 1) { return 2; }
    vec_push(&mut v, 66);
    print_bytes(&v);
    return 0;
}
MKT
run '' 'AB'

# Force multiple input buffer reallocations, with main after the old limit.
printf '// %65536s\nfn main() -> u8 { return 55; }\n' '' > "$tmp/large"
compile large-source < "$tmp/large"
run '' '' 55

compile words <<'MKT'
fn update(dst: &mut [u64; 2], src: &[u64; 2]) {
    dst[0] = src[0] >> 63;
    dst[1] = src[1] & 0xff;
}
fn main() uses io {
    let mut dst: [u64; 2] = [0; 2];
    let src = [0x8000000000000000u64, 0xAB42u64];
    update(&mut dst, &src);
    print_uint(dst[0]);
    print_uint(dst[1]);
}
MKT
run '' '166'

reject unterminated-comment 'fn main() {} /* /* */'
reject bad-escape 'fn main() uses io { print_str("\q"); }'
reject trigraph 'fn main() uses io { print_str("??/"); }'
reject delimiter 'fn main() { let v: u8 = (2]; }'
reject suffix 'fn main() { let v: u8 = 1u8x; }'
reject literal-range 'fn main() { let v: u8 = 256u8; }'
reject decimal-overflow 'fn main() { let v: u64 = 18446744073709551616u64; }'
reject no-main 'fn helper() {}'
reject duplicate 'fn main() {} fn main() {}'
reject missing-argument 'fn f(x: u8) {} fn main() { f(); }'
reject argument-type 'fn f(x: u8) {} fn main() { f(true); }'
reject return-type 'fn main() -> u8 { return false; }'
reject immutable 'fn main() { let x: u8 = 1; x = 2; }'
reject scope 'fn main() -> u8 { if true { let x: u8 = 1; } return x; }'
reject unknown-call 'fn main() { missing(); }'
reject missing-io 'fn main() { println(); }'
reject unsupported-assume 'fn main() { assume false; }'
compile empty-vector <<'MKT'
fn main() { let mut v: Vec<u8> = vec_new(); }
MKT
run '' ''
reject missing-alloc 'fn main() { let mut v: Vec<u8> = vec_new(); let ok = vec_try_reserve(&mut v, 1); }'
reject hex-empty 'fn main() { let x: u64 = 0x; }'
reject hex-digit 'fn main() { let x: u64 = 0xFG; }'
reject hex-overflow 'fn main() { let x: u64 = 0x10000000000000000; }'
reject wrong-length 'fn f(x: &[u64; 2]) {} fn main() { let x: [u64; 1] = [0; 1]; f(&x); }'
reject write-shared 'fn f(x: &[u64; 2]) { x[0] = 1; } fn main() {}'
reject mut-immutable 'fn f(x: &mut [u64; 2]) {} fn main() { let x: [u64; 2] = [0; 2]; f(&mut x); }'
local_pair='let mut a: [u64; 2] = [0; 2];'
reject double-loan "fn f(x: &mut [u64; 2], y: &mut [u64; 2]) {} fn main() { $local_pair f(&mut a, &mut a); }"
reject mixed-loan "fn f(x: &[u64; 2], y: &mut [u64; 2]) {} fn main() { $local_pair f(&a, &mut a); }"
reject read-loan "fn f(x: &mut [u64; 2], y: u64) {} fn main() { $local_pair f(&mut a, a[0]); }"

fault assertion 'assert false;'
fault overflow 'let n: u8 = 255; let v: u8 = n + 1;'
fault underflow 'let n: u32 = 0; let v: u32 = n - 1;'
fault product 'let n: u64 = 9223372036854775808u64; let v: u64 = n * 2;'
fault division 'let n: usize = 0; let v: usize = 3usize / n;'
fault remainder 'let n: usize = 0; let v: usize = 3usize % n;'
fault narrowing 'let n: u32 = 256; let v: u8 = n as u8;'
fault read 'let a: [u8; 1] = [0; 1]; let v: u8 = a[1];'
# A failed assignment must stop before the right-hand side prints anything.
fault write 'let mut a: [u8; 1] = [0; 1]; a[1] = noisy();' \
    'fn noisy() -> u8 uses io { print_str("unexpected"); return 0; }'
fault slice 'let a: [u8; 1] = [0; 1]; print_bytes(&a[0..2]);'
fault reversed 'let a: [u8; 1] = [0; 1]; print_bytes(&a[1..0]);'
fault invariant 'let mut i: usize = 0; while i < 1 invariant i == 0 decreases 1usize - i { i = i + 1; }'
fault decrease 'let mut i: usize = 0; while i < 1 invariant i <= 1 decreases i { i = i + 1; }'
fault shift-byte 'let x: u8 = 255u8 >> 8;'
fault shift-word 'let x: u64 = 1u64 >> 64;'
fault word-bounds 'let a: [u64; 2] = [0; 2]; let x: u64 = a[2];'

# The compiler consumes root source first, then one #file per module.
root='mod util; use util::answer; fn main() -> u8 { return answer(); }'
body='pub fn answer() -> u8 { return 42; }'
module="#file util
$body"
compile modules <<MKT
$root
$module
MKT
run '' '' 42
reject missing-marker "$root
$body"
reject private-function "$root
#file util
fn answer() -> u8 { return 42; }"
reject wrong-module "mod util; use other::answer; fn main() -> u8 { return answer(); }
$module"
reject missing-import "mod util; fn main() -> u8 { return answer(); }
$module"
reject duplicate-module "$root
$module
#file util
pub fn other() {}"
reject undeclared-module "fn main() {}
$module"
reject imported-signature "$root
#file util
pub fn answer(x: u8) -> u8 { return x; }"

compile declared-effects <<'MKT'
mod console;
use console::show;
fn main() uses io { show(42); }
#file console
pub fn show(x: u64) { print_uint(x); }
#spec console
pub fn show(x: u64) uses io;
example show(42);
MKT
run '' '42'
reject missing-effect 'mod console; use console::show; fn main() { show(); }
#file console
pub fn show() { println(); }
#spec console
pub fn show() uses io;'
reject mismatched-contract "$root
$module
#spec util
pub fn answer() -> u32;"
reject wrong-companion "$root
$module
#spec wrong
pub fn answer() -> u8;"
reject unsupported-axiom "$root
$module
#spec util
axiom lie() ensures false;"
reject untyped-requires "$root
$module
#spec util
pub fn answer() -> u8 requires 1;"
reject unbalanced-tail 'fn main() {} ]'
reject missing-return 'fn main() -> u8 { if false { return 7; } }'
reject bad-entry 'fn main(x: u8) -> u8 { return x; }'

compile unsigned <<'MKT'
fn main() uses io {
    let mut b: u8 = !0u8;
    b &= 15;
    b |= 32;
    b ^= mask();
    assert b == 44;
    let n: u32 = !0u32;
    assert n == 4294967295;
    assert !0u64 == 18446744073709551615;
    assert !false;
}
fn mask() -> u8 uses io { print_str("once"); return 3; }
MKT
run '' 'once'
reject immutable-xor 'fn main() { let b: u8 = 1; b ^= 2; }'
reject mixed-width 'fn main() { let mut b: u8 = 1; b |= 2u32; }'
reject boolean-and 'fn main() { let mut b: bool = true; b &= false; }'
reject wrong-complement 'fn main() { let b: bool = !0u64; }'
fault update-overflow 'let mut n: u8 = 255; n += 1;'
fault update-underflow 'let mut n: usize = 0; n -= 1;'

constants="$root
#file util
pub fn answer() -> u8 { return N; }
#spec util
pub fn answer() -> u8;"
compile constant <<MKT
$constants
pub const N: u8 = 0x2a;
MKT
run '' '' 42
compile companion-index <<'MKT'
mod data; use data::first;
fn main() -> u8 { return first(b"a"); }
#file data
pub fn first(s: &[u8]) -> u8 { if s.len() == 0 { return 0; } return s[0]; }
#spec data
pub fn first(s: &[u8]) -> u8 ensures s.len() > 0 ==> result == s[0];
example first([97u8; 1]) == 97;
MKT
run '' '' 97
reject constant-range "$constants pub const N: u8 = 256;"
reject constant-suffix "$constants pub const N: u8 = 5u64;"
reject constant-duplicate "$constants pub const N: u8 = 1; pub const N: u8 = 2;"
reject duplicate-companion "$constants #spec util pub const N: u8 = 42;"
reject constant-undeclared "$root $module #spec absent pub const N: u8 = 42;"
reject constant-hidden "$constants example answer([const N: u8 = 42;]) admits 42;"
reject constant-scope 'mod a; mod b; use a::read; fn main() -> u8 { return read(); }
#file a
pub fn read() -> u8 { return N; }
#file b
pub fn other() {}
#spec b
pub const N: u8 = 1;'

echo 'Makoto bootstrap compiler tests passed'
