#!/bin/sh
# A named triple result transfers ownership once. A fresh call can
# forward its buffer through ? with cleanup on every early return.
set -eu
ulimit -c 0
seed=$1
checked=$2
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-triple-option.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Owned triple option failed (%s)\n' "$1" >&2; exit 1; }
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
fn build(n: usize) -> Option<Vec<[u64; 3]>> uses alloc {
    let mut rows: Vec<[u64; 3]> = vec_new();
    if !vec_try_reserve(&mut rows, 1) { return None; }
    vec_push(&mut rows, [11u64, 900u64, u64::MAX]);
    if n == 0 { return Some(vec_new()); }
    if n > 1 { return None; }
    Some(rows)
}
fn chain(n: usize) -> Option<Vec<[u64; 3]> > uses alloc {
    let values = build(n)?;
    if values.len() != n { return None; }
    Some(values)
}
fn verify(n: usize) -> Option<u64> uses alloc {
    let first = chain(n)?;
    let other: Option<Vec<[u64; 3]>> = build(n);
    let last: Vec<[u64; 3]> = match other { Some(xs) => xs, None => { return None; }, };
    if first.len() == 0 { return Some(last.len() as u64); }
    if first[0][2] != u64::MAX { return None; }
    let total = first[0][0] + last[0][1];
    Some(total)
}
fn main() -> u8 uses alloc {
    if verify(0) != Some(0u64) { return 1; }
    if verify(1) != Some(911u64) { return 2; }
    if verify(2) != None { return 3; }
    0
}
MKT
for tool in "$seed" "$checked"; do
    build "$tmp/source"
    "$tmp/out"
    reject 's/Option<Vec<\[u64; 3\]>>/Option<Vec<[u64; 2]>>/'
    reject 's/Option<Vec<\[u64; 3\]>>/Option<Vec<[usize; 3]>>/'
    reject 's/Option<Vec<\[u64; 3\]> >/Option<Vec<[usize; 2]>>/'
    reject 's/Option<Vec<\[u64; 3\]> >/Option<Vec<[u64; 3]>/'
    reject 's/Some(rows)/Some(\&rows)/'
    reject 's/Some(values)/Some(values[0])/'
    reject 's/let first =/let first: Vec<usize> =/'
    reject 's/let other:/let stale = first; let other:/'
    reject 's/let last:/let stale = other; let last:/'
    reject 's/let last:/let alias = other?; let last:/'
    reject 's/if first.len()/let stale = match other { Some(xs) => true, None => false, }; if first.len()/'
    reject 's/Some(xs) => xs/Some(xs) => first/'
    reject 's/11u64, 900u64, u64::MAX/11u64, 900u64/'
    reject 's/11u64, 900u64, u64::MAX/11u64, 900u64, 1u64, 2u64/'
    reject 's/11u64, 900u64, u64::MAX/11usize, 900u64, 1u64/'
    reject 's/11u64, 900u64, u64::MAX/11u64, false, 1u64/'
    reject 's/let mut rows:/let rows:/'
    trap_bad 's/last\[0\]\[1\]/last[1][1]/'
    trap_bad 's/last\[0\]\[1\]/last[0][3]/'
done
cat > "$tmp/source" <<'MKT'
mod runs;
fn main() {}
#file runs
pub fn start(n: usize) -> Option<Vec<[u64; 3]>> {
    let mut rows: Vec<[u64; 3]> = vec_new();
    if n > 2 { return None; }
    for i in 0usize..n {
        if !vec_try_reserve(&mut rows, 1) { return None; }
        vec_push(&mut rows, [i as u64, 900u64, u64::MAX]);
    }
    Some(rows)
}
#spec runs
pub fn start(n: usize) -> Option<Vec<[u64; 3]>>
    uses alloc
    ensures match result { Some(rows) => rows.len() == n, None => true, };
example start(2) admits Some([[0,900,3],[1,900,u64::MAX]]);
example start(1) forbids Some([]);
example start(0) admits Some([]);
example start(3) admits None;
MKT
tool=$checked
"$checked" < "$tmp/source" > "$tmp/out.c"
[ "$(grep -c '^m_bool admitted=1;' "$tmp/out.c")" = 4 ] || fail 'proposal count'
"${CC:-cc}" -std=c11 -O0 -DMAKOTO_TEST "$tmp/out.c" -o "$tmp/out"
"$tmp/out"
reject 's/\[0,900,3\]/[0,true,3]/'
reject 's/\[0,900,3\]/[0,900]/'
reject 's/\[0,900,3\]/[0,900,3,2]/'
reject 's/\[0,900,3\]/[0usize,900,3]/'
mutate 's/forbids Some(\[\])/admits Some([])/'
"$checked" < "$tmp/bad" > "$tmp/out.c"
"${CC:-cc}" -std=c11 -O0 -DMAKOTO_TEST "$tmp/out.c" -o "$tmp/out"
rc=0
"$tmp/out" > "$tmp/log" 2>&1 || rc=$?
[ "$rc" = 101 ] && grep -q 'Makoto runtime check failed' "$tmp/log" || fail 'false proposal'
printf 'Owned u64 triples passed propagation, matching, 21 invalid programs, two bounds failures and four proposals.\n'
