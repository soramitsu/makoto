#!/bin/sh
# Check translation, host results and runtime refusals as distinct outcomes.
set -eu
compiler=${1:?supply the path to the Makoto bootstrap compiler}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-host.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM

fail() {
    printf '%s failed: %s\n' "$case_name" "$1" >&2
    cat "$tmp/main.mkt" >&2
    exit 1
}

compile() {
    case_name=$1
    cat > "$tmp/main.mkt"
    "$compiler" < "$tmp/main.mkt" > "$tmp/main.c" || fail 'source rejected'
    "${CC:-cc}" -std=c11 -O2 "$tmp/main.c" -o "$tmp/program" || fail 'invalid C'
}

reject() {
    case_name=$1
    printf '%s\n' "$2" > "$tmp/main.mkt"
    code=0
    "$compiler" < "$tmp/main.mkt" > "$tmp/main.c" 2> "$tmp/error" || code=$?
    [ "$code" -eq 1 ] || fail "expected compiler refusal, got status $code"
}

compile reborrow <<'MKT'
fn change(out: &mut [u8]) {
    out[0] = 65;
    out[1] = out[0] + 1;
}
fn append(out: &mut Vec<u8>, bytes: &[u8]) uses alloc {
    assert vec_try_reserve(&mut out, bytes.len());
    vec_extend_from_slice(&mut out, &bytes);
}
fn forward(v: &mut Vec<u8>, b: &mut [u8]) uses alloc {
    assert b.len() == 2;
    change(&mut b);
    append(&mut v, &b);
    assert v.len() == 2 && v[1] == b[1];
    append(&mut v, &b[1..2]);
    append(&mut v, b"");
    assert vec_try_reserve(&mut v, 1);
    vec_push(&mut v, 67);
}
fn main() uses alloc, io {
    let mut data: [u8; 2] = [0; 2];
    let mut buf: Vec<u8> = vec_new();
    forward(&mut buf, &mut data);
    assert data[0] == 65 && data[1] == 66;
    assert buf.len() == 4;
    print_bytes(&buf);
}
MKT
"$tmp/program" > "$tmp/output" || fail 'mutation or vector check'
printf ABBC | cmp - "$tmp/output" || fail 'vector contents'

compile files <<'MKT'
fn argument(n: usize, out: &mut [u8]) -> i64 uses env {
    return os_arg(n, &mut out);
}
fn read_part(h: i64, out: &mut [u8], start: usize, n: usize) -> i64 uses fs {
    return os_read(h, &mut out, start, n);
}
fn main() uses env, fs, io {
    let mut path: [u8; 4096] = [0; 4096];
    let mut data: [u8; 6] = [0; 6];
    data[0] = 23;
    data[5] = 42;
    assert argument(1, &mut data) < 0;
    assert argument(2, &mut data) == 0;
    assert argument(5, &mut data) < 0;
    assert data[0] == 23 && data[5] == 42;
    let len: i64 = argument(1, &mut path);
    assert len > 0;
    let n: usize = len as usize;
    assert os_open(&path, 0, 0) < 0;
    assert os_open(&path, n + 1, 0) < 0;
    assert os_open(&path, 4097, 0) < 0;
    assert os_open(&path, n, 1) < 0;
    assert os_open(&path, n, 255) < 0;
    let handle: i64 = os_open(&path, n, 0);
    assert handle > 0;
    assert read_part(handle, &mut data, 7, 0) < 0;
    assert read_part(handle, &mut data, 5, 2) < 0;
    assert read_part(handle, &mut data, 1, 18446744073709551615) < 0;
    assert read_part(handle, &mut data, 6, 0) == 0;
    assert read_part(handle, &mut data, 1, 2) == 2;
    assert read_part(handle, &mut data, 3, 3) == 2;
    assert read_part(handle, &mut data, 0, 1) == 0;
    assert os_close(handle) == 0;
    assert read_part(handle, &mut data, 0, 1) < 0;
    assert os_close(handle) < 0 && os_close(-1) < 0;
    assert data[0] == 23 && data[5] == 42;
    let dir: i64 = argument(3, &mut path);
    assert dir > 0 && os_open(&path, dir as usize, 0) < 0;
    let link: i64 = argument(4, &mut path);
    assert link > 0 && os_open(&path, link as usize, 0) < 0;
    print_bytes(&data[1..5]);
}
MKT
printf 'A\000B\377' > "$tmp/expected"
cp "$tmp/expected" "$tmp/input bytes"
ln -s 'input bytes' "$tmp/link"
"$tmp/program" "$tmp/input bytes" '' "$tmp" "$tmp/link" > "$tmp/output" || fail 'argument or file result'
cmp "$tmp/expected" "$tmp/output" || fail 'read bytes'
cmp "$tmp/expected" "$tmp/input bytes" || fail 'read-only input changed'

compile output <<'MKT'
fn main() uses fs, env {
    let mut path: [u8; 4096] = [0; 4096];
    let len = os_arg(1, &mut path);
    assert len > 0;
    let n: usize = len as usize;
    let file = os_open(&path, n, 1);
    assert file > 0;
    assert os_open(&path, n, 1) < 0;
    let mut a = [255u8; 5];
    assert os_read(file, &mut a, 0, 1) < 0;
    assert os_write(file, &a, 4, 2) < 0;
    assert os_write(file, &a, usize::MAX, 1) < 0;
    assert os_write(file, &a, 5, 0) == 0;
    assert os_wipe(&mut a[1..4]) == 0;
    assert a[0] == 255 && a[4] == 255;
    assert a[1] == 0 && a[2] == 0 && a[3] == 0;
    assert os_wipe(&mut a[0..0]) == 0;
    assert os_write(file, &a, 1, 4) == 4;
    assert os_sync(file) == 0;
    assert os_close(file) == 0;
    assert os_sync(file) < 0 && os_write(file, &a, 0, 1) < 0;
    let reader = os_open(&path, n, 0);
    assert reader > 0;
    assert os_write(reader, &a, 0, 1) < 0;
    assert os_close(reader) == 0;
}
MKT
"$tmp/program" "$tmp/new file" || fail 'exclusive output or zeroing'
printf '\000\000\000\377' | cmp - "$tmp/new file" || fail 'output span'
reject missing-write 'fn main() uses io { let n = os_write(1, b"x", 0, 1); }'
reject missing-sync 'fn main() uses env { let n = os_sync(1); }'
reject shared-wipe 'fn f(data: &[u8]) { let n = os_wipe(&mut data); } fn main() {}'
reject invalid-wipe 'fn main() { let n = os_wipe(b"x"); }'
reject extra-wipe 'fn main() { let mut a = [1u8; 1]; let n = os_wipe(&mut a, 1); }'

# Dispatch faults from one compiled binary. A normal input must fall through
# to the end. Faults must stop with 101 before any output is produced.
compile faults <<'MKT'
fn write_past(dst: &mut [u8]) { dst[dst.len()] = 1; }
fn main() uses io, alloc {
    let high: i64 = 9223372036854775807;
    let low: i64 = -high - 1;
    let neg: i64 = -1;
    let zero: i64 = 0;
    let mut data: [u8; 1] = [0; 1];
    let mut v: Vec<u8> = vec_new();
    match read_byte() {
        Some(c) => {
            if c == 65 { let x: i64 = high + 1; }
            if c == 66 { let x: i64 = low - 1; }
            if c == 67 { let x: i64 = high * 2; }
            if c == 68 { let x: i64 = low * neg; }
            if c == 69 { let x: i64 = -low; }
            if c == 70 { let x: i64 = low / neg; }
            if c == 71 { let x: i64 = low % neg; }
            if c == 72 { let x: i64 = high / zero; }
            if c == 73 { let x: i64 = low % zero; }
            if c == 74 { let x: u64 = neg as u64; }
            if c == 75 { let x: u8 = high as u8; }
            if c == 76 { let x: i64 = 9223372036854775808u64 as i64; }
            if c == 77 { write_past(&mut data); }
            if c == 78 { vec_extend_from_slice(&mut v, b"x"); }
            if c == 79 { let x: u8 = v[0]; }
            if c == 80 { let x: i64 = low + neg; }
            if c == 81 { let x: i64 = high - neg; }
            if c == 82 { let x: i64 = low * 2; }
            if c == 83 { let x: i64 = neg * low; }
        }
        None => { return; }
    }
    print_str("ok");
}
MKT
printf Z | "$tmp/program" > "$tmp/output" || fail 'fault driver control'
printf ok | cmp - "$tmp/output" || fail 'missing control output'
for input in A B C D E F G H I J K L M N O P Q R S; do
    code=0
    printf '%s' "$input" | "$tmp/program" > "$tmp/output" 2> "$tmp/error" || code=$?
    [ "$code" -eq 101 ] || fail "case $input expected runtime check, got $code"
    [ ! -s "$tmp/output" ] || fail "case $input reached output"
done

# Each intrinsic and every call edge must carry the required effects.
reject missing-alloc 'fn f(v: &mut Vec<u8>) { vec_extend_from_slice(&mut v, b"x"); } fn main() {}'
reject missing-env 'fn main() uses fs { let mut a: [u8; 2] = [0; 2]; let n: i64 = os_arg(1, &mut a); }'
reject missing-open 'fn main() uses env { let h: i64 = os_open(b"file", 4, 0); }'
reject missing-read 'fn main() { let mut a: [u8; 2] = [0; 2]; let n: i64 = os_read(1, &mut a, 0, 1); }'
reject missing-close 'fn main() { let n: i64 = os_close(1); }'
reject missing-io 'fn main() { print_int(0); }'
reject call-alloc 'fn f() uses alloc { let mut v: Vec<u8> = vec_new(); } fn main() { f(); }'
reject call-env 'fn f() uses env { let mut a: [u8; 2] = [0; 2]; let n: i64 = os_arg(1, &mut a); } fn main() uses fs { f(); }'
reject call-fs 'fn f() uses fs { let n: i64 = os_close(0); } fn via() uses fs { f(); } fn main() uses env { via(); }'
reject call-two 'fn f() uses env, fs {} fn main() uses fs { f(); }'
reject duplicate-effect 'fn main() uses env, env {}'
reject shadow-arg 'fn os_arg() {} fn main() {}'
reject shadow-extend 'fn vec_extend_from_slice() {} fn main() {}'
reject range 'fn main() { let x: i64 = 9223372036854775808; }'
reject mixed 'fn main() { let x: i64 = 4; let bad: i64 = x + 1u64; }'
reject signed-index 'fn main() { let a: [u8; 1] = [0; 1]; let i: i64 = 0; let v: u8 = a[i]; }'
reject signed-mode 'fn main() uses fs { let mode: i64 = 0; let fd: i64 = os_open(b"x", 1, mode); }'
reject shared-write 'fn f(a: &[u8]) { a[0] = 1; } fn main() {}'
reject immutable-buffer 'fn main() uses env { let a: [u8; 1] = [0; 1]; let n: i64 = os_arg(1, &mut a); }'
reject alias-bytes 'fn f(a: &mut [u8], b: &[u8]) {} fn main() { let mut a: [u8; 1] = [0; 1]; f(&mut a, &a); }'
reject alias-vector 'fn main() uses alloc { let mut a: Vec<u8> = vec_new(); vec_extend_from_slice(&mut a, &a); }'
reject reborrow-twice 'fn f(a: &mut Vec<u8>, b: &mut Vec<u8>) {} fn main() uses alloc { let mut a: Vec<u8> = vec_new(); f(&mut a, &mut a); }'
reject read-alias 'fn f(b: &mut [u8]) uses fs { let n: i64 = os_read(1, &mut b, 0, b.len()); } fn main() {}'

compile signed <<'MKT'
fn main() uses io {
    let a: i64 = -17;
    let b: i64 = 5;
    let neg: i64 = -5;
    let high: i64 = 9223372036854775807;
    let low: i64 = -high - 1;
    assert a / b == -3 && a % b == -2;
    assert a / neg == 3 && a % neg == -2;
    assert (-a) / neg == -3 && (-a) % neg == 2;
    assert b * neg == -25 && neg * neg == 25;
    assert low * 1 == low && low * 0 == 0;
    assert high + low == -1 && high - high == 0;
    assert a < 0 && 0 > a && low <= a && b >= neg && a != b;
    assert (high as u64) == 9223372036854775807;
    assert (low as i64) == low && (b as u8) == 5;
    print_int(low);
    print_str(" ");
    print_int(high);
}
MKT
"$tmp/program" > "$tmp/output" || fail 'signed expression'
printf '%s' '-9223372036854775808 9223372036854775807' | cmp - "$tmp/output" || fail 'signed output'
echo 'Makoto host, effect, loan and signed arithmetic tests passed'
