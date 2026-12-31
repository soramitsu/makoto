#!/bin/sh
# A record owns its vector independently of the Copy status of the
# elements. Only an individual checked element may be copied.
set -eu
seed=$1
checked=$2
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-record-vectors.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Record vector field failed (%s)\n' "$1" >&2; exit 1; }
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
#[derive(Copy)]
struct Span { start: usize, end: usize, method: u16 }
struct Table { items: Vec<Span> }
fn table(n: usize) -> Option<Table> uses alloc {
    let mut items: Vec<Span> = vec_new();
    for i in 0usize..n {
        if !vec_try_reserve(&mut items, 1) { return None; }
        vec_push(&mut items, Span { start: i, end: i+3, method: 8 });
    }
    Some(Table { items: items })
}
fn read(t: &Table, i: usize) -> Option<Span> {
    if i >= t.items.len() { return None; }
    let span = t.items[i];
    Some(span)
}
fn verify(n: usize) -> Option<usize> uses alloc {
    let t = table(n)?;
    if t.items.len() == 0 { return Some(0); }
    let span = read(&t, n-1)?;
    if span.method != 8 || span.start != t.items[n-1].start { return None; }
    Some(span.end)
}
fn main() uses alloc {
    let ok = match verify(3) { Some(x) => x == 5, None => false, };
    let empty = match verify(0) { Some(x) => x == 0, None => false, };
    assert ok && empty;
}
MKT
for tool in "$seed" "$checked"; do
    build "$tmp/source"
    "$tmp/out"
    reject 's/^struct Table/#[derive(Copy)] struct Table/'
    reject 's/^#\[derive(Copy)\]//'
    reject 's/Some(Table { items: items })/Some(Table { items: \&items })/'
    reject 's/let span = t.items\[i\];/let span = t.items[false];/'
    reject 's/let span = t.items\[i\];/let span: usize = t.items[i];/'
    reject 's/let span = t.items\[i\];/let alias = t.items; let span = alias[i];/'
    reject 's/let span = t.items\[i\];/t.items[i].method = 9; let span = t.items[i];/'
    reject 's/t.items\[n-1\].start/t.items[n-1].unknown/'
    reject 's/let t = table(n)?;/let t = table(n)?; let alias = t.items;/'
    reject 's/vec_push(\&mut items/vec_push(\&items/'
    trap_bad 's/t.items\[n-1\].start/t.items[n].start/'
    trap_bad 's/let span = t.items\[i\]/let span = t.items[i+1]/'
done
cat > "$tmp/source" <<'MKT'
mod ranges;
fn main() {}
#file ranges
pub fn empty(n: usize) -> Option<Table> {
    let items: Vec<Span> = vec_new();
    Some(Table { items: items })
}
#spec ranges
#[derive(Copy)]
pub struct Span { pub start: usize, pub end: usize }
pub struct Table { pub items: Vec<Span> }
pub fn empty(n: usize) -> Option<Table>
    uses alloc
    ensures match result { Some(t) => t.items.len() == n, None => true, };
example empty(1) admits Some(Table { items: [Span { start: 1, end: 2 }] });
example empty(1) forbids Some(Table { items: [] });
example empty(0) admits Some(Table { items: [] });
example empty(2) admits None;
MKT
"$checked" < "$tmp/source" > "$tmp/out.c"
[ "$(grep -c '^m_bool admitted=1;' "$tmp/out.c")" = 4 ] || fail 'proposal count'
"${CC:-cc}" -std=c11 -O0 -DMAKOTO_TEST "$tmp/out.c" -o "$tmp/out"
"$tmp/out"
reject 's/start: 1/start: true/'
reject 's/start: 1/start: missing/'
reject 's/end: 2/start: 2/'
mutate 's/forbids Some/admits Some/'
"$checked" < "$tmp/bad" > "$tmp/out.c"
"${CC:-cc}" -std=c11 -O0 -DMAKOTO_TEST "$tmp/out.c" -o "$tmp/out"
rc=0
"$tmp/out" > "$tmp/log" 2>&1 || rc=$?
[ "$rc" = 101 ] && grep -q 'Makoto runtime check failed' "$tmp/log" || fail 'false proposal'
printf 'Record vector field ownership, projections, proposals and refusal checks passed.\n'

