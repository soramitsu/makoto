#!/bin/sh
# A borrowed range may omit either bound. The missing start is zero and
# the missing end is the length of the same storage. Neither spelling
# weakens the bounds check, the loan check or the operand types.
set -eu
regular=$1
checked=$2
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-open-range.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { echo "Open range failed ($1)" >&2; exit 1; }
cat > "$tmp/input" <<'MKT'
#[derive(Copy)]
struct Row { n: u64, m: u64 }
struct Frame { bytes: Vec<u8>, fixed: [u8; 4], other: Vec<u8> }
fn sum(s: &[u8]) -> u64 {
    let mut t: u64 = 0;
    let mut i: usize = 0;
    while i < s.len() decreases s.len() - i { t = t * 10 + (s[i] as u64); i = i + 1; }
    t
}
fn words(s: &[u64]) -> u64 {
    let mut t: u64 = 0;
    let mut i: usize = 0;
    while i < s.len() decreases s.len() - i { t = t * 10 + s[i]; i = i + 1; }
    t
}
fn rows(s: &[Row]) -> u64 {
    let mut t: u64 = 0;
    let mut i: usize = 0;
    while i < s.len() decreases s.len() - i { t = t * 10 + s[i].n; i = i + 1; }
    t
}
fn fill(s: &mut [u8], tag: &[u8]) {
    let mut i: usize = 0;
    while i < s.len() decreases s.len() - i { s[i] = tag[0]; i = i + 1; }
}
fn lend(f: &mut Frame, a: usize) -> u64 {
    fill(&mut f.bytes[a..], &f.other);
    sum(&f.bytes[..]) * 100 + sum(&f.fixed[2..])
}
fn split(s: &[u8], a: usize) -> u64 { sum(&s[a..]) * 100000 + sum(&s[..a]) }
fn main() uses alloc {
    let a: [u8; 4] = [1, 2, 3, 4];
    assert sum(&a[1..]) == 234;
    assert sum(&a[..3]) == 123;
    assert sum(&a[..]) == 1234;
    assert sum(&a[4..]) == 0 && sum(&a[..0]) == 0;
    assert split(&a, 1) == 23400001;
    let w: [u64; 3] = [5, 6, 7];
    assert words(&w[1..]) == 67 && words(&w[..1]) == 5;
    let r: [Row; 2] = [Row { n: 8, m: 0 }, Row { n: 9, m: 0 }];
    assert rows(&r[1..]) == 9 && rows(&r[..]) == 89;
    let mut v: Vec<u8> = vec_new();
    let mut tag: Vec<u8> = vec_new();
    let ok: bool = vec_try_reserve(&mut v, 3);
    let ready: bool = vec_try_reserve(&mut tag, 1);
    assert ok && ready;
    vec_push(&mut v, 1);
    vec_push(&mut v, 2);
    vec_push(&mut v, 3);
    vec_push(&mut tag, 9);
    assert sum(&v[1..]) == 23;
    fill(&mut v[2..], &tag);
    assert sum(&v[..]) == 129;
    let mut f: Frame = Frame { bytes: v, fixed: a, other: tag };
    let t: u64 = lend(&mut f, 1);
    assert t == 19934;
}
MKT
build() {
    "$compiler" < "$1" > "$tmp/generated.c"
    set --
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" -std=c11 -Werror=return-type "$@" "$tmp/generated.c" -o "$tmp/run"
}
edit() {
    sed "$1" "$tmp/input" > "$tmp/bad"
    if cmp -s "$tmp/input" "$tmp/bad"; then fail "missing edit $1"; fi
}
reject() {
    edit "$1"
    rc=0
    "$compiler" < "$tmp/bad" > "$tmp/output" 2> "$tmp/error" || rc=$?
    [ "$rc" -eq 1 ] || fail "$1"
}
trap_at() {
    edit "$1"
    build "$tmp/bad"
    rc=0
    "$tmp/run" 2> "$tmp/error" || rc=$?
    [ "$rc" -eq 101 ] || fail "bounds $1"
    grep -q 'Makoto runtime check failed' "$tmp/error" || fail "unexpected trap $1"
}
for compiler in "$regular" "$checked"; do
    build "$tmp/input"
    "$tmp/run"
    # The first statement that uses the bound is the one that must trap.
    trap_at 's/assert sum(&a\[1\.\.\]) == 234/assert sum(\&a[5..]) == 0/'
    trap_at 's/assert sum(&a\[\.\.3\]) == 123/assert sum(\&a[..5]) == 0/'
    trap_at 's/lend(&mut f, 1)/lend(\&mut f, 4)/'
    # An index is never a range, and a bound is always a usize.
    reject 's/s\[i\] as u64/s[..] as u64/'
    reject 's/tag\[0\]/tag[0..]/'
    reject 's/&a\[1\.\.\]/\&a[true..]/'
    reject 's/&a\[\.\.3\]/\&a[..false]/'
    # Omitting a bound does not separate two loans of the same storage.
    reject 's/&f\.other)/\&f.bytes[..])/'
    reject 's/&mut v\[2\.\.\], &tag/\&mut v[2..], \&v[..1]/'
    reject 's/f: &mut Frame/f: \&Frame/'
done
echo "Open ranges over six kinds of storage, three bounds checks and seven refusals passed."
