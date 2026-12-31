#!/bin/sh
# A record owns its dynamic word fields. The checked entry copy of
# every such field is independent of later reallocation or disposal.
set -eu
seed=$1
checked=$2
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-word-owners.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { echo "Word vector field failed ($1)" >&2; exit 1; }
build() {
    "$tool" < "$1" > "$tmp/run.c" || fail "$1"
    cc -std=c11 -Werror=return-type "$tmp/run.c" -o "$tmp/run"
}
runtime() {
    sed "$1" "$tmp/valid" > "$tmp/mutant"
    if cmp -s "$tmp/valid" "$tmp/mutant"; then fail "absent mutation $1"; fi
    build "$tmp/mutant"
    rc=0
    "$tmp/run" 2> "$tmp/err" || rc=$?
    [ "$rc" = 101 ] || fail "$1"
}
cat > "$tmp/valid" <<'MKT'
struct Collected {
    code: u8,
    results: Vec<u64>,
}
fn collect(id: u64) -> Collected uses alloc
    ensures result.results.len() == 1 && result.results[0] == id
{
    let mut rows: Vec<u64> = vec_new();
    let ok = vec_try_reserve(&mut rows, 1);
    assert ok;
    vec_push(&mut rows, id);
    Collected { code: 0, results: rows }
}
fn count(v: &Vec<u64>) -> usize { v.len() }
fn first(s: &[u64]) -> u64 { s[0] }
fn bump(s: &mut [u64]) { s[0] += 1u64; }
fn push(v: &mut Vec<u64>, x: u64) uses alloc {
    let ok = vec_try_reserve(&mut v, 1);
    assert ok;
    vec_push(&mut v, x);
}
fn fill(c: &mut Collected, x: u64) uses alloc
    requires c.results.len() == 1
    ensures c.results.len() == old(c).results.len() + 2
    ensures c.results[0] == old(c).results[0] + 2
{
    push(&mut c.results, x);
    let ok = vec_try_reserve(&mut c.results, 8);
    assert ok;
    vec_push(&mut c.results, 99u64);
    bump(&mut c.results);
    c.results[0] += 1u64;
}
fn main() uses alloc {
    let mut values = collect(7);
    let same = collect(7);
    assert values == same;
    assert first(&values.results) == 7;
    fill(&mut values, u64::MAX);
    assert values != same;
    assert count(&values.results) == 3;
    assert values.results[0] == 9;
    assert values.results[1] == u64::MAX;
    let n = values.results.len();
    assert n == 3;
    let item = values.results[2];
    assert item == 99;
    assert vec_capacity(&values.results) >= values.results.len();
    let gone = vec_remove(&mut values.results, 1);
    assert gone == u64::MAX;
    assert values.results[1] == 99;
}
MKT
cat > "$tmp/unsafe" <<'MKT'
#[derive(Copy)] struct C { v:Vec<u64> } fn main(){}
struct C { v:&Vec<u64> } fn main(){}
struct C { v:&mut Vec<u64> } fn main(){}
struct C { v:Vec<u64> } fn f(a:&C) uses alloc { vec_push(&mut a.v,4u64); } fn main(){}
struct C { v:Vec<u64> } fn f(a:&C) { a.v[0]=4u64; } fn main(){}
struct C { v:Vec<u64> } fn f(a:&mut C) { a.v[0]=4usize; } fn main(){}
struct C { v:Vec<u64> } fn f(a:&mut C) uses alloc { vec_push(&mut a.v,4usize); } fn main(){}
struct C { v:Vec<u64> } fn f(a:&mut C) uses alloc { vec_extend_from_slice(&mut a.v,&a.v); } fn main(){}
struct C { v:Vec<u64> } fn f(a:&mut C) uses alloc { vec_push(&mut a.v,a.v[0]); } fn main(){}
struct C { v:Vec<u64> } fn f(a:&mut C) uses alloc { let x:Vec<u64> = a.v; } fn main(){}
struct C { v:Vec<u64> } fn f(a:&mut C) -> Vec<u64> uses alloc { a.v } fn main(){}
struct C { v:Vec<u64> } fn f(a:&mut C) uses alloc { a.v=vec_new(); } fn main(){}
struct C { v:Vec<u64> } fn g(v:&mut Vec<usize>){} fn f(a:&mut C) { g(&mut a.v); } fn main(){}
struct C { v:Vec<u64> } fn g(v:&[usize]){} fn f(a:&mut C) { g(&a.v); } fn main(){}
struct C { v:Vec<u64> } fn g(v:&mut Vec<u64>){} fn f(a:&mut C) { g(&mut a.bad); } fn main(){}
struct C { v:Vec<u64> } fn g(v:&mut Vec<u64>){} fn f(a:&mut C) { g(&mut a.v[0]); } fn main(){}
struct C { v:Vec<u64> } fn f() -> C uses alloc { let v: Vec<usize> = vec_new(); C { v:v } } fn main(){}
struct C { a:Vec<u64>, b:Vec<u64> } fn f()->C uses alloc { let v:Vec<u64> = vec_new(); C { a:v, b:v } } fn main(){}
struct C { v:Vec<u64> } fn main() uses alloc { let v:Vec<u64> = vec_new(); let c=C {v:v}; let x=v.len(); }
struct C { v:Vec<u64> } fn f(a:&mut C) { let x:usize=vec_remove(&mut a.v,0); } fn main(){}
struct C { v:Vec<u64> } fn f(a:&C) { let n=vec_capacity(&a.missing); } fn main(){}
struct C { v:Vec<u64> } fn f(a:&mut C) uses alloc { let ok=vec_try_reserve(&mut a.v,1u64); } fn main(){}
struct C { v:Vec<u64> } fn f(a:&C) uses alloc { let v:&Vec<u64> = &a.v; } fn main(){}
struct C { v:Vec<u64> } fn f(a:&mut C) uses alloc { let v:&mut Vec<u64> = &mut a.v; } fn main(){}
MKT
for tool in "$seed" "$checked"; do
    build "$tmp/valid"
    "$tmp/run"
    runtime 's/c.results\[0\] += 1u64/c.results[3] += 1u64/'
    runtime 's/let item = values.results\[2\]/let item = values.results[3]/'
    runtime 's/let gone = vec_remove(\&mut values.results, 1)/let gone = vec_remove(\&mut values.results, 3)/'
    while IFS= read -r line; do
        rc=0
        printf '%s\n' "$line" | "$tool" > "$tmp/bad.c" 2> "$tmp/err" || rc=$?
        [ "$rc" = 1 ] || fail "$line"
    done < "$tmp/unsafe"
done
tool=$checked
runtime 's/old(c).results\[0\] + 2/old(c).results[0] + 1/'
runtime 's/old(c).results.len() + 2/old(c).results.len() + 1/'
echo 'Owned Vec<u64> fields passed storage, snapshots, five distinct traps and 24 refusals.'

