#!/bin/sh
set -eu
compiler=$1
checked=$2
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-slot.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Vector and scalar loan regression failed (%s)\n' "$1" >&2; exit 1; }
build() {
    "$tool" < "$1" > "$tmp/test.c" || fail "$1"
    cc -std=c11 -Werror=return-type -O1 "$tmp/test.c" -o "$tmp/test"
}
trap_case() {
    tool=$checked
    sed "$2" "$tmp/$1" > "$tmp/mutant"
    if cmp -s "$tmp/mutant" "$tmp/$1"; then fail "$2 absent"; fi
    build "$tmp/mutant"
    code=0
    "$tmp/test" > "$tmp/out" 2> "$tmp/error" || code=$?
    [ "$code" -eq 101 ] || fail "$2 missed"
}
cat > "$tmp/slots" <<'MKT'
fn append(v: &mut Vec<usize>, n: usize) -> bool
    uses alloc
    ensures result ==> v.len() == old(v).len() + 3
{
    let ok = vec_try_reserve(&mut v, 3);
    if !ok { return false; }
    let pair = [11usize,12];
    vec_extend_from_slice(&mut v, &pair);
    vec_push(&mut v, n);
    assert v.len() <= vec_capacity(&v);
    true
}
fn build(n:usize) -> Vec<usize>
    uses alloc
    ensures result.len() == 3 && result[2] == n
{
    let mut v: Vec<usize> = vec_new();
    assert v.len() == 0;
    let ok = append(&mut v,n);
    assert ok;
    v
}
fn view(v:&[usize]) -> usize { v[1] }
fn bump(v:&mut [usize]) { v[0] += 9; }
fn edit(v:&mut Vec<usize>) {
    bump(&mut v[1..2]);
    v[0] += 2;
    assert view(&v) == 21;
}
fn main() uses alloc {
    let mut a = build(usize::MAX);
    assert view(&a) == 12;
    assert a[2] == usize::MAX;
    edit(&mut a);
    bump(&mut a);
    assert a[0] == 22 && view(&a[1..3]) == usize::MAX;
    let x = a[0];
    a[1] = x;
    let bad = vec_try_reserve(&mut a, usize::MAX);
    assert !bad && a.len() == 3 && a[1] == 22;
    let mut b: Vec<usize> = vec_new();
    let count = vec_try_reserve(&mut b, 3);
    assert count;
    vec_extend_from_slice(&mut b, &a);
    assert b[2] == usize::MAX;
    a[2] = 0;
    assert b[2] != a[2];
    let mut words: Vec<u32> = vec_new();
    let room = vec_try_reserve(&mut words, 2);
    assert room;
    vec_push(&mut words, 1u32);
    vec_push(&mut words, u32::MAX);
    assert words[0] == 1u32;
    let word: u32 = words[1];
    assert word == u32::MAX;
}
MKT
cat > "$tmp/byte128" <<'MKT'
fn fill(out:&mut [u8]) {
    out[0] = 7;
    out[out.len()-1] = 9;
}
fn change(out:&mut Vec<u8>, k:usize)
    requires k <= out.len()
    ensures out.len() == old(out).len()
{
    fill(&mut out[1..k]);
}
fn increment(n:&mut u128) {
    n += 1;
}
fn replace(n:&mut u128, x:u128)
    ensures n == x + 1
{
    n = x;
    increment(&mut n);
}
fn main() uses alloc {
    let mut data: Vec<u8> = vec_new();
    let ok = vec_try_reserve(&mut data,4);
    assert ok;
    vec_extend_from_slice(&mut data,b"abcd");
    fill(&mut data);
    change(&mut data,3);
    assert data[0]==7 && data[1]==7 && data[2]==9 && data[3]==9;
    let mut n:u128 = 0;
    let wide:u128 = 18446744073709551616u128;
    replace(&mut n,wide);
    assert n == 18446744073709551617u128;
}
MKT
cat > "$tmp/comma" <<'MKT'
mod examples;
fn main() {
    assert examples::first(4) == 4;
    assert examples::second(5) == 5;
}
#file examples
pub fn first(n:u8,) -> u8 { n }
pub fn second(n:u8) -> u8 { n }
#spec examples
pub fn first(n:u8) -> u8 ensures result == n;
pub fn second(n:u8,) -> u8 ensures result == n;
MKT

for tool in "$compiler" "$checked"; do
    for name in slots byte128 comma; do
        build "$tmp/$name"
        "$tmp/test" || fail "$name"
    done
done
trap_case slots 's/old(v).len() + 3/old(v).len() + 4/'
trap_case slots 's/result\[2\] == n/result[2] != n/'
trap_case slots 's/vec_try_reserve(&mut v, 3)/vec_try_reserve(\&mut v, 2)/'
trap_case slots 's/vec_try_reserve(&mut b, 3)/vec_try_reserve(\&mut b, 2)/'
trap_case slots 's/vec_try_reserve(&mut words, 2)/vec_try_reserve(\&mut words, 0)/'
trap_case slots 's/let x = a\[0\]/let x = a[3]/'
trap_case slots 's/a\[1\] = x/a[3] = x/'
trap_case slots 's/v\[1\.\.2\]/v[1..4]/'
trap_case slots 's/a\[1\.\.3\]/a[2..1]/'
trap_case byte128 's/change(&mut data,3)/change(\&mut data,6)/'
trap_case byte128 's/let wide:u128 = 18446744073709551616u128/let wide:u128 = u128::MAX/'

while read -r source; do
    for tool in "$compiler" "$checked"; do
        code=0
        printf '%s\n' "$source" | "$tool" > "$tmp/rejected.c" 2> "$tmp/error" || code=$?
        [ "$code" -eq 1 ] || fail "$source"
    done
done <<'BAD'
fn main(){ let mut v:Vec<usize> = vec_new(); }
fn main() uses alloc { let mut v:Vec<u32> = vec_new(); vec_push(&mut v, 1u64); }
fn main() uses alloc { let mut v:Vec<u32> = vec_new(); vec_push(&mut v, 1usize); }
fn main() uses alloc { let mut v:Vec<usize> = vec_new(); let x=v; }
fn main() uses alloc { let mut v:Vec<usize> = vec_new(); let x:Vec<usize> = v; }
fn main() uses alloc { let mut v:Vec<usize> = vec_new(); v=vec_new(); }
fn main() uses alloc { let mut v:Vec<usize> = vec_new(); let a:&mut Vec<usize> = &mut v; }
fn main() uses alloc { let mut v:Vec<usize> = vec_new(); let a:&mut [usize] = &mut v; }
fn main() uses alloc { let mut v:Vec<usize> = vec_new(); let a:&[usize] = &v; }
fn main() uses alloc { let v:Vec<usize> = vec_new(); vec_push(&mut v,1); }
fn main() uses alloc { let mut v:Vec<usize> = vec_new(); vec_push(&mut v,1u8); }
fn main() uses alloc { let mut v:Vec<usize> = vec_new(); vec_extend_from_slice(&mut v,b"bad"); }
fn main() uses alloc { let mut v:Vec<usize> = vec_new(); vec_extend_from_slice(&mut v,&v); }
fn main() uses alloc { let mut v:Vec<usize> = vec_new(); vec_extend_from_slice(&mut v,&v[0..0]); }
fn main() uses alloc { let mut v:Vec<usize> = vec_new(); vec_push(&mut v, v.len()); }
fn main() uses alloc { let mut v:Vec<usize> = vec_new(); v[0]=1u64; }
fn main() uses alloc { let mut v:Vec<usize> = vec_new(); let x:u64=v[0]; }
fn main() uses alloc { let mut v:Vec<usize> = vec_new(); let x:Vec<u8> = v; }
fn bad(v:Vec<usize>){} fn main(){}
fn bad(v:&mut Vec<usize>) -> &mut Vec<usize> { &mut v } fn main(){}
fn bad(v:&mut Vec<usize>) -> Vec<usize> uses alloc { v } fn main(){}
fn bad(v:&mut Vec<usize>){ vec_push(&mut v,1); } fn main(){}
fn bad(v:&mut Vec<usize>) uses alloc { let ok=vec_try_reserve(&mut v,4u64); } fn main(){}
fn bad(v:&mut Vec<usize>) -> Vec<u8> uses alloc { v } fn main(){}
fn bad(v:&mut Vec<usize>) uses alloc { vec_push(&mut v[0..1],1); } fn main(){}
fn f(v:&[u64]){} fn bad(v:&mut Vec<usize>){ f(&v); } fn main(){}
fn f(v:&mut [u64]){} fn bad(v:&mut Vec<usize>){ f(&mut v); } fn main(){}
fn f(v:&mut Vec<usize>){} fn bad(v:&mut [usize]){ f(&mut v); } fn main(){}
fn f(v:&mut Vec<usize>){} fn bad(v:&mut Vec<u8>){ f(&mut v); } fn main(){}
fn f(v:&mut [u8]){} fn bad(v:&mut Vec<usize>){ f(&mut v[0..1]); } fn main(){}
fn f(v:&mut [u8], w:&[u8]){} fn bad(v:&mut Vec<u8>){ f(&mut v[0..1],&v); } fn main(){}
fn f(v:&mut u128){} fn bad(v:&mut u64){f(&mut v);} fn main(){}
fn f(a:&mut u128,b:&mut u128){} fn bad(a:&mut u128){f(&mut a,&mut a);} fn main(){}
fn f(a:&mut u128)->&mut u128{ &mut a } fn main(){}
fn f(a:&mut u128){a = 1u64;} fn main(){}
fn f(a:&mut u128){} fn main(){ let v:u128=0; f(&mut v); }
fn f(v:&mut u128){let x:&mut u128 = &mut v;} fn main(){}
fn f(v:&mut u128){let x:&mut u128 = match true { true=>&mut v,false=>&mut v, };} fn main(){}
fn f(v:&mut Vec<usize>){let x:&mut Vec<usize> = match true { true=>&mut v,false=>&mut v, };} fn main(){}
mod a; fn main(){} #file a pub fn f(x:u8){} #spec a pub fn f(x:u8,,);
mod a; fn main(){} #file a pub fn f(x:u8,){} #spec a pub fn f(x:u8,,);
mod a; fn main(){} #file a pub fn f(){} #spec a pub fn f(,);
mod a; fn main(){} #file a pub fn f(x:u8,){} #spec a pub fn f(x:usize);
mod a; fn main(){} #file a pub fn f(x:u8,y:u8){} #spec a pub fn f(x:u8,);
BAD
echo 'Vec<usize>, Vec<u32>, scalar u128 loans and vector slices passed 11 traps and 44 refusals.'
