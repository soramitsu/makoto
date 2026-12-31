#!/bin/sh
set -eu
compiler=$1
checked=$2
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-removal.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Removal and projection regression failed (%s)\n' "$1" >&2; exit 1; }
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
cat > "$tmp/removal" <<'MKT'
#[derive(Copy)] struct Detail { status:u8 }
#[derive(Copy)] struct Fault { at:usize, detail:Detail }
#[derive(Copy)] struct Span { start:usize, end:usize }
fn read(ok:bool) -> Result<Span,Fault>
    ensures is_ok(result) == ok
    ensures ok ==> unwrap_spec(result).start == 1 && unwrap_spec(result).end == 5
    ensures !ok ==> err_spec(result).at == 7 && err_spec(result).detail.status == 26
{
    if ok { Ok(Span{start:1,end:5}) } else { Err(Fault{at:7,detail:Detail{status:26}}) }
}
fn size(ok:bool) -> Result<usize,Fault>
    ensures is_ok(result) == ok
    ensures ok ==> unwrap_spec(result) == 4
    ensures !ok ==> err_spec(result).at == 7 && err_spec(result).detail.status == 26
{
    let s = read(ok)?;
    Ok(s.end - s.start)
}
fn same(x:Result<usize,Fault>) -> bool
    requires is_err(x)
    ensures result && err_spec(x).at == 7
{
    true
}
fn pop(v:&mut Vec<u8>, pos:usize) -> u8
    requires pos < v.len()
    ensures v.len() + 1 == old(v).len()
{
    let c = vec_remove(&mut v, pos);
    c
}
fn remove(v:&mut Vec<usize>, pos:usize) -> usize
    requires pos < v.len()
    ensures v.len() + 1 == old(v).len()
{
    let n = vec_remove(&mut v, pos);
    n
}
fn main() uses alloc {
    let answer = size(true);
    assert answer == Ok(4);
    let bad = size(false);
    assert same(bad);
    let mut bytes:Vec<u8> = vec_new();
    let space = vec_try_reserve(&mut bytes,3);
    assert space;
    vec_extend_from_slice(&mut bytes,b"abc");
    let mid = pop(&mut bytes,1);
    assert mid == 98 && bytes[0] == 97 && bytes[1] == 99;
    let mut v:Vec<usize> = vec_new();
    let reserve = vec_try_reserve(&mut v,4);
    assert reserve;
    let a = [42usize,123,456,789];
    vec_extend_from_slice(&mut v,&a);
    let item = remove(&mut v,1);
    assert item == 123 && v[0] == 42 && v[1] == 456 && v[2] == 789;
    v[0] = vec_remove(&mut v,2);
    assert v.len() == 2 && v[0] == 789 && v[1] == 456;
}
MKT

cat > "$tmp/swap" <<'MKT'
fn reverse(a:&mut [usize]) ensures a.len() == old(a).len()
    ensures a[0] == old(a)[1] && a[1] == old(a)[0] {
    slice_swap(&mut a,0,1);
}
fn main() uses alloc {
    let mut a=[2usize,1,3];
    reverse(&mut a);
    assert a[0] == 1 && a[1] == 2;
    slice_swap(&mut a,0,0);
    assert a[0] == 1;
    slice_swap(&mut a[1..3],1,0);
    assert a[1] == 3 && a[2] == 2;
    let mut b=[20u8,10];
    let mut c=[20u16,10];
    let mut d=[20u32,10];
    let mut e=[20u64,10];
    slice_swap(&mut b,0,1);
    slice_swap(&mut c,0,1);
    slice_swap(&mut d,1,0);
    slice_swap(&mut e,1,0);
    assert b[0] == 10 && b[1] == 20 && c[0] == 10 && c[1] == 20;
    assert d[0] == 10 && d[1] == 20 && e[0] == 10 && e[1] == 20;
    let mut v:Vec<usize> = vec_new();
    let room = vec_try_reserve(&mut v,3);
    assert room;
    vec_extend_from_slice(&mut v,&a);
    slice_swap(&mut v,0,2);
    assert v[0] == 2 && v[1] == 3 && v[2] == 1;
    let mut bytes:Vec<u8> = vec_new();
    let space = vec_try_reserve(&mut bytes,3);
    assert space;
    vec_extend_from_slice(&mut bytes,b"abc");
    slice_swap(&mut bytes,1,2);
    assert bytes[0] == 97 && bytes[1] == 99 && bytes[2] == 98;
}
MKT

for tool in "$compiler" "$checked"; do
    build "$tmp/swap"
    "$tmp/test" || fail 'slice swap'
    build "$tmp/removal"
    "$tmp/test" || fail 'removal'
done
trap_case swap 's/slice_swap(&mut b,0,1)/slice_swap(\&mut b,2,1)/'
trap_case swap 's/slice_swap(&mut c,0,1)/slice_swap(\&mut c,0,2)/'
trap_case swap 's/slice_swap(&mut v,0,2)/slice_swap(\&mut v,0,3)/'
trap_case swap 's/slice_swap(&mut a\[1\.\.3\],1,0)/slice_swap(\&mut a[1..3],2,0)/'
trap_case removal 's/unwrap_spec(result).end == 5/unwrap_spec(result).end == 4/'
trap_case removal 's/err_spec(result).detail.status == 26/err_spec(result).detail.status == 25/'
trap_case removal 's/err_spec(x).at == 7/err_spec(x).at == 6/'
trap_case removal 's/assert same(bad)/assert same(answer)/'
trap_case removal 's/v\[0\] = vec_remove/v[2] = vec_remove/'
trap_case removal 's/vec_remove(&mut v,2)/vec_remove(\&mut v,3)/'
trap_case removal 's/let mid = pop(&mut bytes,1)/let mid = vec_remove(\&mut bytes,3)/'

while read -r source; do
    for tool in "$compiler" "$checked"; do
        code=0
        printf '%s\n' "$source" | "$tool" > "$tmp/rejected.c" 2> "$tmp/error" || code=$?
        [ "$code" -eq 1 ] || fail "$source"
    done
done <<'BAD'
fn slice_swap(s:usize){} fn main(){}
fn f(v:&mut [u8]){slice_swap(&mut v,1);} fn main(){}
fn f(v:&mut [u8]){slice_swap(&mut v,1,2,3);} fn main(){}
fn f(v:&mut [u8]){slice_swap(&mut v,1u8,2);} fn main(){}
fn f(v:&mut [u8]){slice_swap(&mut v,1,2u32);} fn main(){}
fn f(v:&[u8]){slice_swap(&mut v,1,2);} fn main(){}
fn f(v:&mut [u8]){slice_swap(&v,1,2);} fn main(){}
fn f(v:&mut Vec<usize>){slice_swap(&mut v,1,v.len());} fn main(){}
fn f(v:&mut Vec<u8>){slice_swap(&mut v,vec_remove(&mut v,1) as usize,2);} fn main(){}
fn main(){let a=[1usize,2]; slice_swap(&mut a,0,1);}
fn vec_remove(x:u8)->u8{x} fn main(){}
fn f(v:&mut Vec<u8>)->u8{vec_remove(&v,0)} fn main(){}
fn g(v:&mut Vec<u8>)->u8{vec_remove(&mut v,1u32)} fn main(){}
fn f(v:&mut Vec<u8>)->usize{vec_remove(&mut v,0)} fn main(){}
fn f(v:&mut Vec<usize>)->u8{vec_remove(&mut v,0)} fn main(){}
fn f(v:&mut Vec<usize>)->usize{vec_remove(&mut v,v.len())} fn main(){}
fn f(v:&mut [usize])->usize{vec_remove(&mut v,0)} fn main(){}
fn f(v:&mut Vec<u8>)->u8{vec_remove(&mut v,0,1)} fn main(){}
fn f(v:&mut Vec<u8>) ensures vec_remove(&mut v,0) == 2 {} fn main(){}
#[derive(Copy)] struct A{x:u8} fn f(v:Result<A,u8>) ensures err_spec(v).x == 2 {} fn main(){}
#[derive(Copy)] struct A{x:u8} fn f(v:Result<u8,A>) ensures unwrap_spec(v).x == 2 {} fn main(){}
#[derive(Copy)] struct A{x:u8} fn f(v:Result<u8,A>) ensures err_spec(v).bad == 2 {} fn main(){}
#[derive(Copy)] struct A{x:u8} fn f(v:Result<A,A>) ensures is_ok(v).x == 2 {} fn main(){}
#[derive(Copy)] struct A{x:u8} fn f(v:Result<A,A>) ensures err_spec(v).x.y == 2 {} fn main(){}
#[derive(Copy)] struct A{x:u8} fn f(v:Result<A,A>)->u8{unwrap_spec(v).x} fn main(){}
mod a; fn f(v:Result<u8,a::A>) ensures err_spec(v).x == 2 {} fn main(){} #file a #[derive(Copy)] pub struct A{x:u8}
BAD
echo 'Vector removal, slice swaps and checked Result projections passed 11 runtime traps and 26 refusals.'
