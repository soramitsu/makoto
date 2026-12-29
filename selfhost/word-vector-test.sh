#!/bin/sh
# Word vectors stay distinct from usize vectors despite equal storage width.
set -eu
seed=$1
checked=$2
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-word-vectors.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { echo "Vec<u64> test failed ($1)" >&2; exit 1; }
build() {
    "$tool" < "$1" > "$tmp/program.c" || fail "$1"
    cc -std=c11 -Werror=return-type "$tmp/program.c" -o "$tmp/run"
}
runtime() {
    sed "$1" "$tmp/source" > "$tmp/invalid"
    if cmp -s "$tmp/source" "$tmp/invalid"; then fail "missing $1"; fi
    build "$tmp/invalid"
    rc=0
    "$tmp/run" 2> "$tmp/err" || rc=$?
    [ "$rc" = 101 ] || fail "$1"
}
cat > "$tmp/source" <<'MKT'
fn grow(a: &mut Vec<u64>, value: u64) uses alloc
    ensures a.len() == old(a).len() + 1
    ensures a[a.len() - 1] == value
    ensures a@.len() == old(a)@.len() + 1
    ensures capacity(a) >= capacity(old(a))
    ensures forall |k in 0..old(a).len()| a@[k] == old(a)@[k]
{
    let ok = vec_try_reserve(&mut a, 1);
    assert ok;
    vec_push(&mut a, value);
}
fn fresh() -> Vec<u64> uses alloc
    ensures result.len() == 4 && result[0] == 3u64
    ensures result@.len() == 4 && result@[1] == u64::MAX
{
    let mut values: Vec<u64> = vec_new();
    grow(&mut values, 3u64);
    grow(&mut values, 18446744073709551615u64);
    let words: [u64; 2] = [7,9];
    let space = vec_try_reserve(&mut values, words.len());
    assert space;
    vec_extend_from_slice(&mut values, &words);
    values
}
fn peek(v: &Vec<u64>, i: usize) -> u64
    requires i < v.len()
    ensures result == v[i]
{
    let capacity = vec_capacity(&v);
    assert capacity >= v.len();
    v[i]
}
fn preserve(v: &mut Vec<u64>) uses alloc
    ensures v@ == old(v)@
{
    let ok = vec_try_reserve(&mut v, 32);
    assert ok;
}
fn mark(s: &mut [u64]) { s[0] = 17u64; }
fn view(s: &[u64]) -> u64 { s[0] }
fn shrink(v: &mut Vec<u64>) -> u64 {
    let got = vec_remove(&mut v, 1);
    v[0] += 1u64;
    got
}
fn main() uses alloc {
    let mut values = fresh();
    assert peek(&values, 1) == u64::MAX;
    preserve(&mut values);
    ghost let prior = values@;
    let removed = shrink(&mut values);
    assert removed == u64::MAX;
    assert prior[1] == removed && prior.len() == values.len() + 1;
    assert values.len() == 3;
    assert values[0] == 4u64 && values[1] == 7u64;
    mark(&mut values[1..2]);
    assert view(&values[1..3]) == 17u64;
    assert values[2] == 9u64;
    slice_swap(&mut values, 0, 2);
    assert values[0] == 9u64 && values[2] == 4u64;
    let denied = vec_try_reserve(&mut values, usize::MAX);
    assert !denied && values.len() == 3;
}
MKT
cat > "$tmp/unsafe" <<'MKT'
fn main(){ let mut v:Vec<u64> = vec_new(); }
fn main() uses alloc { let mut v:Vec<u64> = vec_new(); let x=v; }
fn main() uses alloc { let mut v:Vec<u64> = vec_new(); let x:Vec<u64> = v; }
fn main() uses alloc { let mut v:Vec<u64> = vec_new(); v=vec_new(); }
fn main() uses alloc { let mut v:Vec<u64> = vec_new(); let a:&mut Vec<u64> = &mut v; }
fn main() uses alloc { let mut v:Vec<u64> = vec_new(); let a:&Vec<u64> = &v; }
fn main() uses alloc { let mut v:Vec<u64> = vec_new(); let a:&mut [u64] = &mut v; }
fn main() uses alloc { let mut v:Vec<u64> = vec_new(); let a:&[u64] = &v; }
fn main() uses alloc { let v:Vec<u64> = vec_new(); vec_push(&mut v,1); }
fn main() uses alloc { let mut v:Vec<u64> = vec_new(); vec_push(&mut v,1usize); }
fn main() uses alloc { let mut v:Vec<u64> = vec_new(); vec_extend_from_slice(&mut v,b"bad"); }
fn main() uses alloc { let mut v:Vec<u64> = vec_new(); vec_extend_from_slice(&mut v,&v); }
fn main() uses alloc { let mut v:Vec<u64> = vec_new(); vec_extend_from_slice(&mut v,&v[0..0]); }
fn main() uses alloc { let mut v:Vec<u64> = vec_new(); vec_push(&mut v,v[0]); }
fn main() uses alloc { let mut v:Vec<u64> = vec_new(); v[0]=1usize; }
fn main() uses alloc { let mut v:Vec<u64> = vec_new(); let x:usize=v[0]; }
fn main() uses alloc { let mut v:Vec<u64> = vec_new(); let x:Vec<usize> = v; }
fn main() uses alloc { let mut v:Vec<u64> = vec_new(); let x:usize=vec_remove(&mut v, 0); }
fn main() uses alloc { let mut v:Vec<u64> = vec_new(); let x:u64=vec_remove(&mut v, 0u64); }
fn main() uses alloc { let mut v:Vec<u64> = vec_new(); let words=[1usize,2]; vec_extend_from_slice(&mut v,&words); }
fn bad(v:Vec<u64>){} fn main(){}
fn bad(v:&mut Vec<u64>) -> &mut Vec<u64> { &mut v } fn main(){}
fn bad(v:&Vec<u64>) -> &Vec<u64> { &v } fn main(){}
fn bad(v:&mut Vec<u64>) -> Vec<u64> uses alloc { v } fn main(){}
fn bad(v:&mut Vec<u64>){ vec_push(&mut v,1); } fn main(){}
fn bad(v:&mut Vec<u64>) uses alloc { let ok=vec_try_reserve(&mut v,4u64); } fn main(){}
fn bad(v:&mut Vec<u64>) -> Vec<usize> uses alloc { v } fn main(){}
fn bad(v:&mut Vec<u64>) uses alloc { vec_push(&mut v[0..1],1); } fn main(){}
fn bad(v:&Vec<u64>) uses alloc { vec_push(&mut v,1); } fn main(){}
fn bad(v:&Vec<u64>) { v[0] += 3; } fn main(){}
fn bad(v:&Vec<u64>) { let x=vec_remove(&mut v,0); } fn main(){}
fn bad(v:&Vec<u64>) { slice_swap(&mut v,0,1); } fn main(){}
fn f(v:&[usize]){} fn bad(v:&mut Vec<u64>){ f(&v); } fn main(){}
fn f(v:&mut [usize]){} fn bad(v:&mut Vec<u64>){ f(&mut v); } fn main(){}
fn f(v:&mut Vec<u64>){} fn bad(v:&mut [u64]){ f(&mut v); } fn main(){}
fn f(v:&mut Vec<u64>){} fn bad(v:&mut Vec<usize>){ f(&mut v); } fn main(){}
fn f(v:&mut Vec<usize>){} fn bad(v:&mut Vec<u64>){ f(&mut v); } fn main(){}
fn f(v:&Vec<u64>){} fn bad(v:&mut Vec<u64>){ f(&mut v); } fn main(){}
fn f(v:&Vec<u64>){} fn bad(v:&mut Vec<usize>){ f(&v); } fn main(){}
fn f(v:&mut Vec<u64>){} fn bad(v:&Vec<u64>){ f(&mut v); } fn main(){}
fn f(v:&mut [u64], w:&[u64]){} fn bad(v:&mut Vec<u64>){ f(&mut v[0..1],&v); } fn main(){}
fn f(v:&mut Vec<u64>, w:&Vec<u64>){} fn bad(v:&mut Vec<u64>){ f(&mut v,&v); } fn main(){}
fn f(v:&mut Vec<u64>){let x:&mut Vec<u64> = match true { true=>&mut v,false=>&mut v, };} fn main(){}
fn f(v:&Vec<u64>){let x:&Vec<u64> = match true { true=>&v,false=>&v, };} fn main(){}
fn f(v:&mut Vec<u64>){let x:u64 = v@[0];} fn main(){}
fn f(v:&mut Vec<u64>){ghost let s=v@; let x=s[0];} fn main(){}
fn f(v:&mut Vec<u64>) requires old(v)@.len() == 1 {} fn main(){}
fn f(v:&mut Vec<u64>) ensures v@ == b"bad" {} fn main(){}
MKT
for tool in "$seed" "$checked"; do
    build "$tmp/source"
    "$tmp/run" || fail roundtrip
    runtime 's/let removed = shrink/let x = vec_remove(\&mut values, 4); let removed = shrink/'
    runtime 's/peek(&values, 1)/peek(\&values, 4)/'
    runtime 's/mark(&mut values\[1\.\.2\])/mark(\&mut values[1..4])/'
    runtime 's/mark(&mut values\[1\.\.2\])/mark(\&mut values[1..1])/'
    runtime 's/v\[0\] += 1u64/v[0] += u64::MAX/'
    runtime 's/vec_try_reserve(&mut a, 1)/vec_try_reserve(\&mut a, 0)/'
    while IFS= read -r program; do
        rc=0
        printf '%s\n' "$program" | "$tool" > "$tmp/invalid.c" 2> "$tmp/err" || rc=$?
        [ "$rc" = 1 ] || fail "$program"
    done < "$tmp/unsafe"
done
tool=$checked
runtime 's/a@\[k\] == old(a)@\[k\]/a@[k] != old(a)@[k]/'
runtime 's/ensures v@ == old(v)@/ensures v@ != old(v)@/'
runtime 's/result@\[1\] == u64::MAX/result@[1] != u64::MAX/'
echo 'Vec<u64> ownership, loans, slices and Seq<u64> snapshots passed 48 refusals and nine distinct traps.'

