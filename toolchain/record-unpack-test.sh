#!/bin/sh
# A let may name every scalar field of a plain record. The source is
# one direct call, evaluated once, or one Copy local that stays readable.
set -eu
regular=$1
checked=$2
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-record-unpack.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { echo "Record unpacking failed ($1)" >&2; exit 1; }
cat > "$tmp/input" <<'MKT'
struct Out { n: usize, ok: bool, total: u64 }
#[derive(Copy)]
struct P { a: u8, b: i64, c: bool }
struct Q { a: u8, b: i64, c: bool }
struct V { a: Vec<u8>, b: u8 }
fn step(x: u8, y: u64) -> Out { Out { n: 3, ok: x == 1, total: y } }
fn tick(x: &mut u8, y: u64) -> Out { x = 9; Out { n: 3, ok: true, total: y } }
fn set(x: &mut u8) -> u64 { x = 9; 1 }
fn take(p: P) -> i64 { let P { c, a, b } = p; assert c && a == 4; b }
fn main() {
    let mut x: u8 = 1;
    let Out { n, ok, total, } = step(x, 9);
    assert n == 3 && ok && total == 9;
    assert x == 1;
    let p: P = P { a: 4, b: -5, c: true };
    let q: Q = Q { a: 4, b: -5, c: true };
    let r: i64 = take(p);
    assert r == -5 && q.a == 4;
    let P { b, a, c } = p;
    assert a == 4 && b == -5 && c && p.a == 4;
}
MKT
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
for compiler in "$regular" "$checked"; do
    "$compiler" < "$tmp/input" > "$tmp/generated.c"
    set --
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" -std=c11 -Werror=return-type "$@" "$tmp/generated.c" -o "$tmp/run"
    "$tmp/run"
    # Every field appears once, under its own name and record.
    reject 's/let P { b, a, c }/let P { b, a }/'
    reject 's/let P { b, a, c }/let P { b, a, a }/'
    reject 's/let P { b, a, c }/let P { b, a, d }/'
    reject 's/let P { b, a, c }/let Q { b, a, c }/'
    reject 's/let Out { n, ok, total, }/let P { a, b, c }/'
    # A record that is not Copy cannot be read twice, and a vector
    # cannot leave its owner through this form.
    reject 's/let P { b, a, c } = p/let Q { b, a, c } = q/'
    reject 's/let P { b, a, c } = p/let v: V = V { a: vec_new(), b: 1 }; let V { a, b } = v/'
    # The new names are immutable and never shadow an older one.
    reject 's/assert x == 1;/total = 1;/'
    reject 's/let P { b, a, c } = p/let a: u8 = 1; let P { b, a, c } = p/'
    # As for a pair, a call that borrows exclusively needs its own let.
    reject 's/step(x, 9)/tick(\&mut x, 9)/'
    reject 's/step(x, 9)/step(x, set(\&mut x))/'
done
echo "Record unpacking and eleven refusals passed."
