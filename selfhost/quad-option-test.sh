#!/bin/sh
# A named quadruple result transfers ownership once. A fresh call can
# forward its buffer through ? with cleanup on every early return.
set -eu
ulimit -c 0
seed=$1
checked=$2
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-quadruple-option.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Owned quadruple option failed (%s)\n' "$1" >&2; exit 1; }
build() {
    "$tool" < "$1" > "$tmp/out.c" || fail "$1"
    set -- -std=c11 -O0 -Werror=return-type -Werror=incompatible-pointer-types
    if [ "${examples:-0}" = 1 ]; then
        set -- "$@" -DMAKOTO_TEST -DMAKOTO_REQUIRE_ALL_EXAMPLES
    fi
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
fn build(n: usize) -> Option<Vec<[usize; 4]>> uses alloc {
    let mut rows: Vec<[usize; 4]> = vec_new();
    if !vec_try_reserve(&mut rows, 1) { return None; }
    vec_push(&mut rows, [11usize, 900usize, 13usize, usize::MAX]);
    if n == 0 { return Some(vec_new()); }
    if n > 1 { return None; }
    Some(rows)
}
fn chain(n: usize) -> Option<Vec<[usize; 4]> > uses alloc {
    let values = build(n)?;
    if values.len() != n { return None; }
    Some(values)
}
fn verify(n: usize) -> Option<usize> uses alloc {
    let first = chain(n)?;
    let other: Option<Vec<[usize; 4]>> = build(n);
    let last: Vec<[usize; 4]> = match other { Some(xs) => xs, None => { return None; }, };
    if first.len() == 0 { return Some(last.len()); }
    if first[0][3] != usize::MAX || last[0][2] != 13 { return None; }
    let total = first[0][0] + last[0][1];
    Some(total)
}
fn main() -> u8 uses alloc {
    if verify(0) != Some(0usize) { return 1; }
    if verify(1) != Some(911usize) { return 2; }
    if verify(2) != None { return 3; }
    0
}
MKT
for tool in "$seed" "$checked"; do
    build "$tmp/source"
    "$tmp/out"
    reject 's/Option<Vec<\[usize; 4\]>>/Option<Vec<[u64; 4]>>/'
    reject 's/Option<Vec<\[usize; 4\]>>/Option<Vec<[usize; 3]>>/'
    reject 's/Option<Vec<\[usize; 4\]> >/Option<Vec<[usize; 2]>>/'
    reject 's/Option<Vec<\[usize; 4\]> >/Option<Vec<[u64; 3]>>/'
    reject 's/Option<Vec<\[usize; 4\]> >/Option<Vec<[usize; 4]>/'
    reject 's/Some(rows)/Some(\&rows)/'
    reject 's/Some(values)/Some(values[0])/'
    reject 's/let first =/let first: Vec<usize> =/'
    reject 's/let other:/let stale = first; let other:/'
    reject 's/let last:/let stale = other; let last:/'
    reject 's/let last:/let alias = other?; let last:/'
    reject 's/if first.len()/let stale = match other { Some(xs) => true, None => false, }; if first.len()/'
    reject 's/Some(xs) => xs/Some(xs) => first/'
    reject 's/11usize, 900usize, 13usize, usize::MAX/11usize, 900usize/'
    reject 's/11usize, 900usize, 13usize, usize::MAX/11usize, 900usize, 12usize/'
    reject 's/11usize, 900usize, 13usize, usize::MAX/11usize, 900usize, 1usize, 2usize, 3usize/'
    reject 's/11usize, 900usize, 13usize, usize::MAX/11u64, 900usize, 1usize, 2usize/'
    reject 's/11usize, 900usize, 13usize, usize::MAX/11usize, false, 1usize, 2usize/'
    reject 's/let mut rows:/let rows:/'
    trap_bad 's/last\[0\]\[1\]/last[1][1]/'
    trap_bad 's/last\[0\]\[1\]/last[0][4]/'
done
cat > "$tmp/source" <<'MKT'
mod runs;
fn main() {}
#file runs
pub fn start(n: usize) -> Option<Vec<[usize; 4]>> {
    let mut rows: Vec<[usize; 4]> = vec_new();
    if n > 2 { return None; }
    for i in 0usize..n {
        if !vec_try_reserve(&mut rows, 1) { return None; }
        vec_push(&mut rows, [i, 900usize, 13usize, usize::MAX]);
    }
    Some(rows)
}
#spec runs
pub fn start(n: usize) -> Option<Vec<[usize; 4]>>
    uses alloc
    ensures match result { Some(rows) => rows.len() == n, None => true, };
example start(2) admits Some([[0,900,3,8],[1,900,13,usize::MAX]]);
example start(1) forbids Some([]);
example start(0) admits Some([]);
example start(3) admits None;
MKT
tool=$checked
examples=1
build "$tmp/source"
[ "$(grep -c '^m_bool admitted=1;' "$tmp/out.c")" = 4 ] || fail 'proposal count'
"$tmp/out"
reject 's/\[0,900,3,8\]/[0,true,3,8]/'
reject 's/\[0,900,3,8\]/[0,900,3]/'
reject 's/\[0,900,3,8\]/[0,900,3,2,1]/'
reject 's/\[0,900,3,8\]/[0u64,900,3,8]/'
mutate 's/forbids Some(\[\])/admits Some([])/'
build "$tmp/bad"
rc=0
"$tmp/out" > "$tmp/log" 2>&1 || rc=$?
[ "$rc" = 101 ] && grep -q 'Makoto runtime check failed' "$tmp/log" || fail 'false proposal'
printf 'Owned [usize;4] rows passed propagation, matching, 23 invalid programs, two bounds failures and four proposals.\n'

