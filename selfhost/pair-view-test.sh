#!/bin/sh
# Borrowed pair vectors lend only the initialized prefix to one call.
# Binding a row into a local copies both words into independent storage.
set -eu
seed=$1
checked=$2
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-pair-view.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Word pair view failed (%s)\n' "$1" >&2; exit 1; }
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
struct Frontier { edges: Vec<[usize; 2]> }
fn read(edges: &[[usize; 2]], i: usize, j: usize) -> usize {
    let edge = edges[i];
    edge[j]
}
fn total(edges: &[[usize; 2]]) -> usize {
    let mut out = 0usize;
    for i in 0usize..edges.len() {
        let a = read(&edges, i, 0);
        let b = edges[i][1];
        out += a + b;
    }
    out
}
fn independent(edges: &[[usize; 2]]) -> bool {
    let mut row: [usize; 2] = edges[0];
    row[1] = 99;
    edges[0][1] == 300 && row[1] == 99
}
fn visible(f: &Frontier) -> usize {
    total(&f.edges)
}
fn both(edges: &[[usize; 2]], f: &mut Frontier) -> usize {
    edges.len() + f.edges.len()
}
fn main() uses alloc {
    let mut rows: Vec<[usize; 2]> = vec_new();
    if !vec_try_reserve(&mut rows, 2) { assert false; }
    vec_push(&mut rows, [10usize, 300usize]);
    vec_push(&mut rows, [12usize, 400usize]);
    assert independent(&rows);
    assert total(&rows) == 722;
    assert read(&rows, 1, 1) == 400;
    let mut f = Frontier { edges: vec_new() };
    if !vec_try_reserve(&mut f.edges, 1) { assert false; }
    vec_push(&mut f.edges, [4usize, 8usize]);
    let size = both(&rows, &mut f);
    assert size == 3;
    assert visible(&f) == 12;
}
MKT
for tool in "$seed" "$checked"; do
    build "$tmp/source"
    "$tmp/out"
    reject 's/\&\[\[usize; 2\]\]/\&[[usize; 3]]/'
    reject 's/\&\[\[usize; 2\]\]/\&[[u64; 2]]/'
    reject 's/\&\[\[usize; 2\]\]/\&mut [[usize; 2]]/'
    reject 's/let edge = edges\[i\]/let edge: [usize; 1] = edges[i]/'
    reject 's/let edge = edges\[i\]/let edge = edges[false]/'
    reject 's/let edge = edges\[i\]/let borrowed = edges; let edge = edges[i]/'
    reject 's/let b = edges\[i\]\[1\]/let b = edges[i][false]/'
    reject 's/row\[1\] = 99/edges[0][1] = 99/'
    reject 's/independent(\&rows)/independent(\&mut rows)/'
    reject 's/total(\&f.edges)/total(\&mut f.edges)/'
    reject 's/both(\&rows, \&mut f)/both(\&f.edges, \&mut f)/'
    trap_bad 's/read(\&rows, 1, 1)/read(\&rows, 2, 0)/'
    trap_bad 's/read(\&rows, 1, 1)/read(\&rows, 1, 2)/'
done
cat > "$tmp/source" <<'MKT'
mod edges;
fn main() {}
#file edges
pub fn first(rows: &[[usize; 2]]) -> Option<usize> {
    if rows.len() == 0 { return None; }
    Some(rows[0][0])
}
#spec edges
pub fn first(rows: &[[usize; 2]]) -> Option<usize>
    ensures match result { Some(n) => rows.len() > 0 && n == rows[0][0], None => rows.len() == 0, };
example first([[300, 0],[1, 2]]) admits Some(300);
example first([[300, 0],[1, 2]]) forbids Some(301);
example first([]) admits None;
MKT
"$checked" < "$tmp/source" > "$tmp/out.c"
[ "$(grep -c '^m_bool admitted=1;' "$tmp/out.c")" = 3 ] || fail 'proposal count'
"${CC:-cc}" -std=c11 -O0 -DMAKOTO_TEST "$tmp/out.c" -o "$tmp/out"
"$tmp/out"
reject 's/\[300, 0\]/[true]/'
reject 's/\[300, 0\]/300/'
reject 's/\[300, 0\]/[unknown]/'
mutate 's/forbids Some(301)/admits Some(301)/'
"$checked" < "$tmp/bad" > "$tmp/out.c"
"${CC:-cc}" -std=c11 -O0 -DMAKOTO_TEST "$tmp/out.c" -o "$tmp/out"
rc=0
"$tmp/out" > "$tmp/log" 2>&1 || rc=$?
[ "$rc" = 101 ] && grep -q 'Makoto runtime check failed' "$tmp/log" || fail 'false proposal'
printf 'Shared word pair views, copies, bounds and refusal checks passed.\n'

