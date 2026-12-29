#!/bin/sh
# Independently owned arguments must be moved once or released on failure.
# A mutable record lends a row only through a call with disjoint arguments.
set -eu
seed=$1
checked=$2
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-paired-buffers.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Paired buffers failed (%s)\n' "$1" >&2; exit 1; }
build() {
    "$tool" < "$1" > "$tmp/out.c" || fail "$1"
    set -- -std=c11 -O0 -Werror=return-type -Werror=incompatible-pointer-types
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" "$tmp/out.c" -o "$tmp/out"
}
mutate() {
    sed "$1" "$tmp/source" > "$tmp/bad"
    if cmp -s "$tmp/source" "$tmp/bad"; then fail "missing $1"; fi
}
reject() {
    mutate "$1"
    rc=0
    "$tool" < "$tmp/bad" > "$tmp/bad.c" 2> "$tmp/error" || rc=$?
    [ "$rc" = 1 ] || fail "accepted $1"
    grep -q 'unsupported or invalid' "$tmp/error" || fail "diagnostic $1"
}
trap_bad() {
    mutate "$1"
    build "$tmp/bad"
    rc=0
    "$tmp/out" > "$tmp/log" 2>&1 || rc=$?
    [ "$rc" = 101 ] || fail "status $rc for $1"
    grep -q 'Makoto runtime check failed' "$tmp/log" || fail "runtime diagnostic $1"
}
cat > "$tmp/source" <<'MKT'
struct Table { values: Vec<Vec<u8>>, children: Vec<Vec<usize>>, order: Vec<usize> }
fn table() -> Table uses alloc
    ensures result.children.len() == 0 && result.values.len() == 0
{
    Table { values: vec_new(), children: vec_new(), order: vec_new() }
}
fn append(t: &mut Table, raw: Vec<u8>, children: Vec<usize>, pos: usize)
    -> Option<()> uses alloc
{
    let n = t.children.len();
    if pos > n { return None; }
    let a = vec_try_reserve(&mut t.values, 1);
    let b = vec_try_reserve(&mut t.children, 1);
    if !a || !b { return None; }
    vec_push(&mut t.values, raw);
    vec_push(&mut t.children, children);
    Some(())
}
fn starts(a: &[u8], b: &[u8]) -> bool {
    a.len() > 0 && b.len() > 0 && a[0] == b[0]
}
fn store(t: &mut Table, raw: Vec<u8>, children: Vec<usize>) -> Option<usize>
    uses alloc
    ensures match result { Some(i) => i < t.values.len() && raw.len() == 1, None => true, }
{
    if raw.len() != 1 { return None; }
    let n = t.values.len();
    let pos = 0usize;
    if pos < n && starts(&t.values[pos], &raw) { return Some(pos); }
    append(&mut t, raw, children, pos)?;
    if n >= t.values.len() { return None; }
    Some(n)
}
fn one(x: u8) -> Option<Vec<u8>> uses alloc {
    let mut raw: Vec<u8> = vec_new();
    if !vec_try_reserve(&mut raw, 1) { return None; }
    vec_push(&mut raw, x);
    Some(raw)
}
fn insert(t: &mut Table, x: u8, i: usize) -> Option<usize> uses alloc {
    let raw = one(x)?;
    let mut row: Vec<usize> = vec_new();
    if !vec_try_reserve(&mut row, 1) { return None; }
    vec_push(&mut row, i);
    store(&mut t, raw, row)
}
fn leaf(t: &mut Table, x: u8) -> Option<usize> uses alloc {
    let text = one(x)?;
    store(&mut t, text, vec_new())
}
fn copy(data: &[u8]) -> Option<Vec<u8>> uses alloc {
    if data.len() == 0 || data[0] == 99 { return None; }
    one(data[0])
}
fn check(t: &Table, i: usize) -> bool uses alloc {
    match copy(&t.values[i]) {
        Some(bytes) => starts(&bytes, b"a"),
        None => false,
    }
}
fn edge(t: &Table, i: usize) -> usize {
    t.children[i][0]
}
fn main() uses alloc {
    let mut t = table();
    let a = match insert(&mut t, 97u8, 307) { Some(i) => i, None => 99usize, };
    let b = match insert(&mut t, 97u8, 100) { Some(i) => i, None => 99usize, };
    let c = match leaf(&mut t, 99u8) { Some(i) => i, None => 99usize, };
    assert a == 0 && b == 0 && c == 1;
    assert edge(&t, 0) == 307;
    let yes = check(&t, 0);
    let no = check(&t, 1);
    assert yes && !no;
}
MKT
for tool in "$seed" "$checked"; do
    build "$tmp/source"
    "$tmp/out"
    reject 's/append(\&mut t, raw, children, pos)?;/& let after = children.len();/'
    reject 's/append(\&mut t, raw, children, pos)?;/& let after = raw.len();/'
    reject 's/append(\&mut t, raw, children, pos)?;/& &/'
    reject 's/append(\&mut t, raw, children, pos)?;/for i in 0usize..2usize { & }/'
    reject 's/append(\&mut t, raw, children, pos)/append(\&mut t, raw, raw, pos)/'
    reject 's/append(\&mut t, raw, children, pos)/append(\&mut t, raw, children, children.len())/'
    reject 's/children: Vec<usize>, pos: usize/children: Vec<usize>, pos: \&[u8]/'
    reject 's/starts(\&t.values\[pos\], \&raw)/starts(\&t.values[true], \&raw)/'
    reject 's/starts(\&t.values\[pos\], \&raw)/starts(\&t.values[pos], \&t.values[pos])/'
    reject 's/Some(bytes) => starts(\&bytes, b"a")/Some(bytes) => starts(\&mut bytes, b"a")/'
    reject 's/store(\&mut t, text, vec_new())/store(\&mut t, text, vec_new(1))/'
    reject 's/store(\&mut t, raw, row)/store(\&mut t, raw, \&row)/'
    trap_bad 's/check(\&t, 1)/check(\&t, 2)/'
done
printf 'Paired buffer moves, anonymous byte matches, row loans and refusal checks passed.\n'
