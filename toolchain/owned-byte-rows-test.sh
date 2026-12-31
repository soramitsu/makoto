#!/bin/sh
# Local rows own their nested byte buffers. A moved local must be
# empty at cleanup and a named option must drop every live member.
set -eu
seed=$1
checked=$2
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-owned-byte-rows.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Owned byte rows failed (%s)\n' "$1" >&2; exit 1; }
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
struct Row { serial: usize, parts: Vec<Vec<u8>> }
fn single(i: usize) -> Option<Row> uses alloc {
    let mut parts: Vec<Vec<u8>> = vec_new();
    let mut word: Vec<u8> = vec_new();
    if !vec_try_reserve(&mut word, 1) { return None; }
    vec_push(&mut word, 65u8);
    if !vec_try_reserve(&mut parts, 1) { return None; }
    vec_push(&mut parts, word);
    Some(Row { serial: i, parts: parts })
}
fn collect(n: usize) -> Option<Vec<Row>> uses alloc {
    let mut rows: Vec<Row> = vec_new();
    for i in 0usize..n {
        let item = single(i)?;
        if item.serial != i { return None; }
        if !vec_try_reserve(&mut rows, 1) { return None; }
        vec_push(&mut rows, item);
        if i == 3 { return None; }
    }
    Some(rows)
}
fn use_rows(n: usize) -> Option<usize> uses alloc {
    let pending: Option<Vec<Row>> = collect(n);
    let extra: Option<Vec<Row>> = collect(n);
    let rows: Vec<Row> = match pending { Some(xs) => xs, None => { return None; }, };
    let second = collect(n)?;
    if rows.len() == 0 { return Some(0); }
    Some(rows[0].serial + second[n-1].serial)
}
fn main() uses alloc {
    let empty = match use_rows(0) { Some(i) => i == 0, None => false, };
    let several = match use_rows(3) { Some(i) => i == 2, None => false, };
    let fail = match use_rows(4) { Some(i) => false, None => true, };
    assert empty && several && fail;
}
MKT
for tool in "$seed" "$checked"; do
    build "$tmp/source"
    "$tmp/out"
    reject 's/^struct Row/#[derive(Copy)] struct Row/'
    reject 's/Vec<Vec<u8>>/Vec<Vec<usize>>/'
    reject 's/vec_push(\&mut rows, item)/vec_push(\&rows, item)/'
    reject 's/vec_push(\&mut rows, item)/vec_push(\&mut rows, \&item)/'
    reject 's/vec_push(\&mut rows, item);/vec_push(\&mut rows, item); vec_push(\&mut rows, item);/'
    reject 's/if i == 3/if item.serial == 3/'
    reject 's/let item = single(i)?;/let item = single(i)?; let copy = item;/'
    reject 's/let second =/let stale = rows[0]; let second =/'
    reject 's/let second =/let stale = rows[0].parts; let second =/'
    reject 's/let second =/let stale = pending?; let second =/'
    reject 's/let second = collect(n)?/let second = extra?/'
    reject 's/Some(xs) => xs/Some(xs) => extra/'
    trap_bad 's/second\[n-1\]/second[n]/'
done
cat > "$tmp/source" <<'MKT'
mod groups;
fn main() {}
#file groups
pub fn empty(n: usize) -> Option<Vec<Row>> {
    let out: Vec<Row> = vec_new();
    Some(out)
}
#spec groups
pub struct Row { pub serial: usize, pub parts: Vec<Vec<u8>> }
pub fn empty(n: usize) -> Option<Vec<Row>>
    uses alloc
    ensures match result { Some(rows) => rows.len() <= n, None => true, };
example empty(1) admits Some([Row { serial: 5, parts: [[0], [255]] }]);
example empty(0) forbids Some([Row { serial: 5, parts: [] }]);
example empty(0) admits Some([]);
example empty(2) admits None;
MKT
"$checked" < "$tmp/source" > "$tmp/out.c"
[ "$(grep -c '^m_bool admitted=1;' "$tmp/out.c")" = 4 ] || fail 'proposal count'
"${CC:-cc}" -std=c11 -O0 -DMAKOTO_TEST "$tmp/out.c" -o "$tmp/out"
"$tmp/out"
reject 's/\[255\]/[256]/'
reject 's/\[255\]/[true]/'
reject 's/\[255\]/255/'
mutate 's/forbids Some/admits Some/'
"$checked" < "$tmp/bad" > "$tmp/out.c"
"${CC:-cc}" -std=c11 -O0 -DMAKOTO_TEST "$tmp/out.c" -o "$tmp/out"
rc=0
"$tmp/out" > "$tmp/log" 2>&1 || rc=$?
[ "$rc" = 101 ] && grep -q 'Makoto runtime check failed' "$tmp/log" || fail 'false proposal'
printf 'Owned byte row cleanup, matching, proposals and refusal checks passed.\n'

