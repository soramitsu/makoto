#!/bin/sh
# A named pair result transfers ownership once. A fresh call can
# forward its buffer through ? with cleanup on every early return.
set -eu
seed=$1
checked=$2
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-pair-option.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Owned pair option failed (%s)\n' "$1" >&2; exit 1; }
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
fn build(n: usize) -> Option<Vec<[usize; 2]>> uses alloc {
    let mut tmp: Vec<[usize; 2]> = vec_new();
    if !vec_try_reserve(&mut tmp, 1) { return None; }
    vec_push(&mut tmp, [11usize, 900usize]);
    if n == 0 { return Some(vec_new()); }
    if n > 1 { return None; }
    Some(tmp)
}
fn chain(n: usize) -> Option<Vec<[usize; 2]> > uses alloc {
    let rows = build(n)?;
    if rows.len() != n { return None; }
    Some(rows)
}
fn verify(n: usize) -> Option<usize> uses alloc {
    let first = chain(n)?;
    let other: Option<Vec<[usize; 2]>> = build(n);
    let last: Vec<[usize; 2]> = match other { Some(xs) => xs, None => { return None; }, };
    if first.len() == 0 { return Some(last.len()); }
    let total = first[0][0] + last[0][1];
    Some(total)
}
fn main() uses alloc {
    let empty = match verify(0) { Some(n) => n == 0, None => false, };
    let one = match verify(1) { Some(n) => n == 911, None => false, };
    let none = match verify(2) { Some(n) => false, None => true, };
    assert empty && one && none;
}
MKT
for tool in "$seed" "$checked"; do
    build "$tmp/source"
    "$tmp/out"
    reject 's/Option<Vec<\[usize; 2\]>>/Option<Vec<[usize; 3]>>/'
    reject 's/Option<Vec<\[usize; 2\]>>/Option<Vec<[u64; 2]>>/'
    reject 's/Option<Vec<\[usize; 2\]> >/Option<Vec<usize>>/'
    reject 's/Option<Vec<\[usize; 2\]> >/Option<Vec<[usize; 2]>/'
    reject 's/Some(tmp)/Some(\&tmp)/'
    reject 's/Some(rows)/Some(rows[0])/'
    reject 's/let first =/let first: Vec<usize> =/'
    reject 's/let other:/let stale = first; let other:/'
    reject 's/let last:/let stale = other; let last:/'
    reject 's/let last:/let alias = other?; let last:/'
    reject 's/if first.len()/let stale = match other { Some(xs) => true, None => false, }; if first.len()/'
    reject 's/Some(xs) => xs/Some(xs) => first/'
    trap_bad 's/last\[0\]\[1\]/last[1][1]/'
done
cat > "$tmp/source" <<'MKT'
mod edges;
fn main() {}
#file edges
pub fn first(n: usize) -> Option<Vec<[usize; 2]>> {
    let mut tmp: Vec<[usize; 2]> = vec_new();
    if n > 2 { return None; }
    for i in 0usize..n {
        if !vec_try_reserve(&mut tmp, 1) { return None; }
        vec_push(&mut tmp, [i, 900usize]);
    }
    Some(tmp)
}
#spec edges
pub fn first(n: usize) -> Option<Vec<[usize; 2]>>
    uses alloc
    ensures match result { Some(rows) => rows.len() == n, None => true, };
example first(2) admits Some([[0, 900],[1, 900]]);
example first(1) forbids Some([]);
example first(0) admits Some([]);
example first(3) admits None;
MKT
"$checked" < "$tmp/source" > "$tmp/out.c"
[ "$(grep -c '^m_bool admitted=1;' "$tmp/out.c")" = 4 ] || fail 'proposal count'
"${CC:-cc}" -std=c11 -O0 -DMAKOTO_TEST "$tmp/out.c" -o "$tmp/out"
"$tmp/out"
reject 's/\[0, 900\]/[true, true]/'
reject 's/\[0, 900\]/[900]/'
reject 's/\[0, 900\]/[0, 900, 2]/'
mutate 's/forbids Some(\[\])/admits Some([])/'
"$checked" < "$tmp/bad" > "$tmp/out.c"
"${CC:-cc}" -std=c11 -O0 -DMAKOTO_TEST "$tmp/out.c" -o "$tmp/out"
rc=0
"$tmp/out" > "$tmp/log" 2>&1 || rc=$?
[ "$rc" = 101 ] && grep -q 'Makoto runtime check failed' "$tmp/log" || fail 'false proposal'
printf 'Owned pair option propagation, matching, proposal and refusal checks passed.\n'

