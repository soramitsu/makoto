#!/bin/sh
# Records own both their flags and their inline pair buffers.
# The old state snapshot must survive replacement or reallocation.
set -eu
seed=$1
checked=$2
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-inline-fields.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Inline fields failed (%s)\n' "$1" >&2; exit 1; }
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
struct Frontier {
    seen: Vec<bool>,
    edges: Vec<[usize; 2]>,
}
fn frontier() -> Frontier uses alloc
    ensures result.seen.len() == 0 && result.edges.len() == 0
{
    Frontier { seen: vec_new(), edges: vec_new() }
}
fn push(f: &mut Frontier, a: usize, b: usize) -> bool uses alloc
    ensures result ==> f.edges.len() > 0 && f.seen.len() == f.edges.len()
{
    if !vec_try_reserve(&mut f.seen, 1) { return false; }
    let room = vec_try_reserve(&mut f.edges, 1);
    if !room { return false; }
    vec_push(&mut f.seen, false);
    vec_push(&mut f.edges, [a, b]);
    true
}
fn mark(f: &mut Frontier, i: usize) -> bool
    ensures result ==> i < f.seen.len() && f.seen[i]
{
    if i >= f.seen.len() { return false; }
    if !f.seen[i] { f.seen[i] = true; }
    true
}
fn visited(f: &Frontier, i: usize) -> bool {
    let bit = f.seen[i];
    bit
}
fn read(f: &Frontier, i: usize, j: usize) -> usize {
    let value = f.edges[i][j];
    value
}
fn main() uses alloc {
    let mut f = frontier();
    let a = push(&mut f, 101, 110);
    let b = push(&mut f, 202, 330);
    assert a && b;
    assert !visited(&f, 0) && !visited(&f, 1);
    let first = mark(&mut f, 0);
    let again = mark(&mut f, 0);
    let bad = mark(&mut f, 2);
    assert first && again && !bad;
    assert visited(&f, 0) && !visited(&f, 1);
    assert read(&f, 0, 1) == 110;
    assert read(&f, 1, 0) == 202;
}
MKT
for tool in "$seed" "$checked"; do
    build "$tmp/source"
    "$tmp/out"
    reject 's/^struct Frontier/#[derive(Copy)] struct Frontier/'
    reject 's/Vec<\[usize; 2\]>/Vec<[usize; 3]>/'
    reject 's/Vec<\[usize; 2\]>/Vec<[u64; 2]>/'
    reject 's/vec_push(\&mut f.edges/vec_push(\&f.edges/'
    reject 's/vec_push(\&mut f.seen/vec_push(\&f.seen/'
    reject 's/vec_push(\&mut f.seen, false)/vec_push(\&mut f.seen, a)/'
    reject 's/\[a, b\]/[a]/'
    reject 's/\[a, b\]/[a, true]/'
    reject 's/f.seen\[i\] = true/f.seen[i] = i/'
    reject 's/f.seen\[i\] = true/f.seen[false] = true/'
    reject 's/f.seen\[i\] = true/f.seen[i] += true/'
    reject 's/mark(f: \&mut Frontier/mark(f: \&Frontier/'
    reject 's/let bit =/let stale = f.seen; let bit =/'
    reject 's/let value =/let stale = f.edges; let value =/'
    reject 's/let value = f.edges\[i\]\[j\]/let value = f.edges[i]/'
    reject 's/let value = f.edges\[i\]\[j\]/let value = f.edges[i][false]/'
    reject 's/let bit =/let bit: usize =/'
    trap_bad 's/read(\&f, 0, 1)/read(\&f, 2, 1)/'
    trap_bad 's/read(\&f, 0, 1)/read(\&f, 0, 2)/'
    trap_bad 's/visited(\&f, 1)/visited(\&f, 2)/'
    trap_bad 's/f.seen\[i\] = true/f.seen[2] = true/'
done
printf 'Record-owned flags, inline pairs, bounds and refusal checks passed.\n'
