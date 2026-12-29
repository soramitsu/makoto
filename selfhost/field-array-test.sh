#!/bin/sh
set -eu
compiler=$1
checked=$2
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-field-array.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Array and record regression failed (%s)\n' "$1" >&2; exit 1; }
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
cat > "$tmp/storage" <<'MKT'
#[derive(Copy)]
struct Cell {
    bits: [bool; 3],
    windows: [i64; 3],
    rows: [usize; 3],
}
fn initial() -> Cell {
    Cell { bits: [false;3], windows: [-1;3], rows: [0;3] }
}
fn bump(r: &mut Cell, index: usize)
    requires index < r.windows.len()
    ensures r.windows[index] == old(r).windows[index] + 3
    ensures r.bits[index] != old(r).bits[index]
    ensures r.rows[index] == old(r).rows[index] + 5
{
    r.bits[index] = !r.bits[index];
    r.windows[index] += 3;
    r.rows[index] += 5;
}
fn touch(data: &mut [usize]) {
    data[0] = 1;
}
fn first(data: &[usize]) -> usize { data[0] }
fn main() {
    let mut a = initial();
    let b = a;
    assert a == b;
    let mut copy = a.bits;
    copy[2] = true;
    assert !a.bits[2] && copy[2];
    bump(&mut a,1);
    assert a != b && a.bits[1] && !b.bits[1];
    assert a.windows[1] == 2 && b.windows[1] == -1;
    assert a.rows[1] == 5 && b.rows[1] == 0;
    touch(&mut a.rows);
    assert first(&a.rows) == 1;
    let mut v = [true, false, true];
    let mut w: [i64;3] = [i64::MIN, 0, i64::MAX];
    let mut sizes: [usize;3] = [1, 2, 3];
    let saved = Cell { bits: v, windows: w, rows: sizes };
    v[0] = false;
    w[0] += 1;
    sizes[0] = 4;
    assert saved.bits[0] && saved.windows[0] == i64::MIN && saved.rows[0] == 1;
    assert v.len() == 3 && w.len() == 3 && sizes.len() == 3;
    a.bits = v;
    a.windows = w;
    a.rows = sizes;
    w[0] = 0;
    assert a.bits == [false, false, true] && a.windows[0] != w[0];
    assert a.rows == [4usize, 2, 3];
}
MKT
cat > "$tmp/records" <<'MKT'
#[derive(Copy)] struct Trouble { offset:usize, bytes:[u8;2] }
#[derive(Copy)] struct Value { value:u8 }
fn parse(yes:bool)->Result<Value,Trouble>
    ensures match result { Ok(v)=>v.value==7, Err(e)=>e.offset==3 && e.bytes[1]==2, }
{
    if yes { Ok(Value{value:7}) }
    else { Err(Trouble{offset:3,bytes:[1,2]}) }
}
fn next_value(yes:bool)->Result<i64,Trouble> {
    let x=parse(yes)?;
    Ok(x.value as i64)
}
fn forward(yes:bool)->Result<Value,Trouble> {
    let x=next_value(yes)?;
    Ok(Value{value:x as u8})
}
fn same() -> Result<Value, Value> { Ok(Value{value:1}) }
fn main() {
    assert same() == Ok(Value{value:1});
    assert forward(false) == Err(Trouble{offset:3,bytes:[1,2]});
    assert next_value(true) == Ok(7);
    assert parse(false) == forward(false);
    assert parse(true) != forward(false);
    let code = match next_value(false) { Ok(a)=>a as usize, Err(e)=>e.offset, };
    assert code == 3;
}
MKT
cat > "$tmp/public" <<'MKT'
mod policy;
fn forward(v: u32) -> Result<(),policy::Issue>
    ensures match result { Ok(_) => policy::valid(v), Err(err) => err.got == v, }
{
    let upper = policy::LIMIT;
    if v < upper { Ok(()) } else { Err(policy::Issue{got:v}) }
}
fn main() {
    let mut a = policy::KEY;
    let b = policy::KEY;
    let mut w: [u32;2] = policy::MASK;
    a[0] = 0;
    w[0] = 0;
    assert b[0] == 97 && a[0] == 0;
    assert w[1] == 8;
    assert forward(0) == Ok(());
    assert forward(7) == Err(policy::Issue{got:7});
    assert forward(policy::LIMIT) == Err(policy::Issue{got:3});
}
#file policy
pub fn limit() -> u32 { LIMIT }
#spec policy
pub const LIMIT: u32 = 3;
pub const KEY: [u8;4] = b"abcd";
pub const MASK: [u32;2] = [7,8];
#[derive(Copy)]
pub struct Issue { pub got:u32 }
pub spec fn valid(a:u32) -> bool { a < LIMIT }
pub fn limit() -> u32
    ensures result == LIMIT;
example limit() admits 3;
example limit() forbids 4;
MKT
cat > "$tmp/fields" <<'MKT'
#[derive(Copy)] struct Source {
    bytes: [u8;3], small: [u16;2], wide: [u32;3], words: [u64;2], items: [usize;3],
}
#[derive(Copy)] struct State {
    cell:Source, data:[u8;4],
}
fn add(cell:&mut Source, data:&[u8]) { cell.bytes[0] = data[0]; }
fn rotate(dst:&mut [u8], src:&[u8]) { dst[1] = src[0]; }
fn small(dst:&mut [u16], src:&[u32]) { dst[0] = src[0] as u16; }
fn wide(dst:&mut [u32], src:&[u16]) { dst[0] = src[0] as u32; }
fn word(dst:&mut [u64], src:&[usize]) { dst[0] = src[0] as u64; }
fn item(dst:&mut [usize], src:&[u64]) { dst[0] = src[0] as usize; }
fn change(s:&mut State, n:usize)
    ensures s.cell.bytes[0] == old(s).data[1]
    ensures s.data[2] == old(s).data[1]
{
    add(&mut s.cell, &s.data[1..n]);
    rotate(&mut s.data[1..n], &s.cell.bytes[0..1]);
}
fn main() {
    let mut initial = Source { bytes:[0;3], small:[1;2], wide:[2,3,4], words:[5;2], items:[6,7,8] };
    let mut s = State { cell:initial, data:[9,10,11,12] };
    change(&mut s, 4);
    assert s.cell.bytes[0] == 10 && s.data[2] == 10;
    small(&mut initial.small[0..1], &initial.wide[1..2]);
    wide(&mut initial.wide[2..3], &initial.small[0..1]);
    word(&mut initial.words[1..2], &initial.items[2..3]);
    item(&mut initial.items[0..2], &initial.words[1..2]);
    assert initial.small[0] == 3 && initial.wide[2] == 3;
    assert initial.words[1] == 8 && initial.items[0] == 8;
}
MKT

# An affine scalar error moves with its result. Keep the original
# zero-client fixture as well as an execution that observes both arms.
cat > "$tmp/issue" <<'MKT'
struct Issue{x:u8} fn f()->Result<u8,Issue>{Err(Issue{x:1})} fn main(){}
MKT
cat > "$tmp/consume" <<'MKT'
struct Issue{x:u8}
fn f()->Result<u8,Issue>{Err(Issue{x:1})}
fn choose(n:u8) -> Result<u8,Issue>
    ensures match result { Ok(x) => x == n, Err(e) => e.x == 1, }
{
    if n == 0 { return Err(Issue{x:1}); }
    Ok(n)
}
fn forward(n:u8) -> Result<u16,Issue>
{
    let x: u8 = choose(n)?;
    Ok(x as u16)
}
fn return_name() -> Result<u8,Issue> {
    let named: Result<u8,Issue> = f();
    named
}
fn rewrap() -> Result<bool,Issue> {
    let call: Result<u8,Issue> = f();
    match call {
        Ok(x) => { return Ok(x > 0); }
        Err(e) => { return Err(e); }
    }
}
fn main() uses io {
    let initial: Result<u8,Issue> = return_name();
    let transferred: Result<u8,Issue> = initial;
    match transferred {
        Ok(x) => print_uint(99),
        Err(e) => {
            let v: Issue = e;
            print_uint(v.x as u64);
        }
    }
    match forward(7) { Ok(x) => print_uint(x as u64), Err(e) => print_uint(98), }
    match forward(0) { Ok(x) => print_uint(97), Err(e) => print_uint(e.x as u64), }
    match rewrap() { Ok(x) => print_uint(96), Err(e) => print_uint(e.x as u64), }
    let mut i: usize = 0;
    while i < 2
        decreases 2 - i
    {
        let current: Result<u8,Issue> = f();
        match current { Ok(x) => print_uint(95), Err(e) => print_uint(e.x as u64), }
        i = i + 1;
    }
}
MKT

for tool in "$compiler" "$checked"; do
    build "$tmp/consume"
    out=$("$tmp/test") || fail consume
    [ "$out" = 171111 ] || fail "affine match, move, return and propagation"
    for name in storage records public fields issue; do
        build "$tmp/$name"
        "$tmp/test" || fail "$name"
    done
done
trap_case consume 's/e.x == 1/e.x == 2/'
trap_case consume 's/x == n/x != n/'
trap_case storage 's/old(r).windows\[index\] + 3/old(r).windows[index] + 4/'
trap_case storage 's/\[-1;3\]/[i64::MAX;3]/'
trap_case storage 's/copy\[2\] = true/copy[3] = true/'
trap_case records 's/e.offset==3/e.offset==4/'
trap_case public 's/err.got == v/err.got != v/'
trap_case fields 's/change(&mut s, 4)/change(\&mut s, 5)/'
trap_case fields 's/s.data\[1\.\.n\]/s.data[3..n]/'
trap_case fields 's/initial.words\[1\.\.2\]/initial.words[1..3]/'

while read -r source; do
    for tool in "$compiler" "$checked"; do
        code=0
        printf '%s\n' "$source" | "$tool" > "$tmp/rejected.c" 2> "$tmp/error" || code=$?
        [ "$code" -eq 1 ] || fail "$source"
    done
done <<'BAD'
fn main(){ let a:[bool;2]=[false,1]; }
fn main(){ let a:[bool;1]=[true;2]; }
fn main(){ let a:[i64;2]=[1u64,2]; }
fn main(){ let a:[i64;2]=[true;2]; }
fn main(){ let a:[i64;2]=[1,2,3]; }
fn main(){ let a:[i64;2]=[-1,-2]; let b:[bool;2]=a; }
fn main(){ let mut a:[i64;2]=[1,2]; a[0]=false; }
fn main(){ let mut a:[bool;2]=[true,false]; a[0]+=true; }
fn main(){ let a:[bool;2]=[true,false]; a[0]=true; }
fn main(){ let a:[bool;2]=[true,false]; assert a==[1,2]; }
fn main(){ let a:[i64;2]=[1,-2]; assert a==[1,2,3]; }
#[derive(Copy)] struct A{x:[i64;2]} fn main(){let a=A{x:[0;1]};}
#[derive(Copy)] struct A{x:[bool;2]} fn main(){let a=A{x:[false;2]}; a.x[0]=true;}
#[derive(Copy)] struct A{x:[usize;2]} fn f(a:&mut [usize], b:&[usize]){} fn main(){let mut r=A{x:[0;2]}; f(&mut r.x,&r.x);}
#[derive(Copy)] struct A{x:[usize;2]} fn f(a:&mut [usize], b:&A){} fn main(){let mut r=A{x:[0;2]}; f(&mut r.x,&r);}
#[derive(Copy)] struct A{x:[usize;2]} fn f(a:&mut A, b:&[usize]){} fn main(){let mut r=A{x:[0;2]}; f(&mut r,&r.x);}
#[derive(Copy)] struct A{x:[bool;2]} fn main(){let mut a=A{x:[true;2]}; a.x=[false;3];}
struct Issue{x:u8} fn f()->Result<u8,Issue>{Err(Issue{x:1})} fn main(){let a: Result<u8,Issue> = f(); let b: Result<u8,Issue> = a; match a {Ok(x)=>{}, Err(e)=>{}}}
struct Issue{x:u8} fn f()->Result<u8,Issue>{Err(Issue{x:1})} fn main(){let a: Result<u8,Issue> = f(); match a {Ok(x)=>{}, Err(e)=>{}} match a {Ok(x)=>{}, Err(e)=>{}}}
struct Issue{x:u8} fn f()->Result<u8,Issue>{Err(Issue{x:1})} fn main(){let a: Result<u8,Issue> = f(); match a {Ok(x)=>{}, Err(e)=>{let b: Issue=e; let c: Issue=e;}}}
struct Issue{x:u8} fn f()->Result<u8,Issue>{Err(Issue{x:1})} fn main(){let a: Result<u8,Issue> = f(); match a {Ok(x)=>{}, Err(e)=>{ let x:u8=e.x; }} match a { Ok(y)=>{}, Err(err)=>{} }}
struct Issue{x:u8} fn f()->Result<u8,Issue>{Err(Issue{x:1})} fn main(){let v:Issue=Issue{x:2}; let a:Result<u8,Issue> = Err(v); let b:Result<u8,Issue> = Err(v);}
struct Issue{x:u8} fn f()->Result<u8,Issue>{Err(Issue{x:1})} fn main(){let a: Result<u8,Issue> = f(); let mut i:usize=0; while i<2 decreases 2-i { match a{Ok(x)=>{},Err(e)=>{ let y:u8=e.x; }} i=i+1; }}
struct Issue{x:u8} struct Other{x:u8} fn f()->Result<u8,Issue>{Err(Issue{x:1})} fn main(){let a = f(); let b = a; match a { Ok(x)=>{}, Err(e)=>{} }}
struct Issue{x:u8} struct Other{x:u8} fn f()->Result<u8,Issue>{Err(Issue{x:1})} fn main(){let a = f(); let b:Result<u8,Issue> = a; let c:Result<u8,Issue> = a;}
struct Issue{x:u8} struct Other{x:u8} fn f()->Result<u8,Issue>{Err(Issue{x:1})} fn main(){let a = f(); match a { Ok(x)=>{}, Err(e)=>{ match a { Ok(y)=>{}, Err(err)=>{} } } }}
struct Issue{x:u8} struct Other{x:u8} fn f()->Result<u8,Issue>{Err(Issue{x:1})} fn main(){let a = f(); match a { Ok(x)=>{}, Err(e)=>{ let v:Issue = e; let x:u8=e.x; } }}
struct Issue{x:u8} struct Other{x:u8} fn f()->Result<u8,Issue>{Err(Issue{x:1})} fn main(){let a = f(); let b:Result<u8,Issue> = a; let c:Result<u8,Issue> = b; let d:Result<u8,Issue> = b;}
struct Issue{x:u8} struct Other{x:u8} fn f()->Result<u8,Issue>{Err(Issue{x:1})} fn main(){let a = f(); let b:Result<u16,Issue> = a;}
struct Issue{x:u8} struct Other{x:u8} fn f()->Result<u8,Issue>{Err(Issue{x:1})} fn main(){let a = f(); let b:Result<u8,Other> = a;}
struct Issue{x:u8} struct Other{x:u8} fn f()->Result<u8,Issue>{Err(Issue{x:1})} fn main(){let e:Issue=Issue{x:1}; let a:Result<u8,Issue> = Err(e); let x:u8=e.x;}
struct Issue{x:u8} struct Other{x:u8} fn f()->Result<u8,Issue>{Err(Issue{x:1})} fn main(){let e:Issue=Issue{x:1}; let a:Result<u8,Issue> = Err(e); let y:Result<u8,Issue> = Err(e);}
struct Issue{x:u8} struct Other{x:u8} fn f()->Result<u8,Issue>{Err(Issue{x:1})} fn main(){let e:Issue=Issue{x:1}; let a:Result<u8,Issue> = Ok(e);}
struct Issue{x:u8} struct Other{x:u8} fn f()->Result<u8,Issue>{Err(Issue{x:1})} fn main(){let a:Result<u8,Issue> = Err(Other{x:1});}
struct Issue{x:u8} struct Other{x:u8} fn f()->Result<u8,Issue>{Err(Issue{x:1})} fn main(){let a:Result<u8,Issue> = Err(Issue{x:256});}
struct Issue{x:u8} struct Other{x:u8} fn f()->Result<u8,Issue>{Err(Issue{x:1})} fn main(){let a:Result<u8,Issue> = Ok(300);}
struct Issue{x:u8} struct Other{x:u8} fn f()->Result<u8,Issue>{Err(Issue{x:1})} fn main(){let a:Result<u8,Issue> = Err(1);}
struct Issue{x:u8} struct Other{x:u8} fn f()->Result<u8,Issue>{Err(Issue{x:1})} fn g()->Result<u8,Other>{let v=f()?; Ok(v)} fn main(){}
struct Issue{x:u8} struct Nested{y:Issue} fn f()->Result<u8,Nested>{Ok(1)} fn main(){}
struct Bad{x:Vec<u8>} fn f()->Result<u8,Bad>{Ok(1)} fn main(){}
#[linear] struct Bad{x:u8} fn f()->Result<u8,Bad>{Ok(1)} fn main(){}
struct Issue{x:u8} fn f()->Result<u8,Issue>{Err(Issue{x:1})} fn g()->Result<bool,Issue>{let a=f(); match a { Ok(x)=>{return Ok(true);} Err(e)=>{let v:Issue=e; return Err(e);} }} fn main(){}
struct Issue{x:u8} fn f()->Result<u8,Issue>{Err(Issue{x:1})} fn g()->Result<u8,Issue>{let a=f(); match a { Ok(x)=>{} Err(e)=>{} } a} fn main(){}
#[derive(Copy)] struct Issue{x:u8} fn f()->Result<u8,Issue>{Err(1)} fn main(){}
#[derive(Copy)] struct Issue{x:u8} fn f()->Result<u8,Issue>{Err(Issue{x:256})} fn main(){}
#[derive(Copy)] struct A{x:u8} #[derive(Copy)] struct B{x:u8} fn f()->Result<u8,A>{Err(B{x:1})} fn main(){}
#[derive(Copy)] struct A{x:u8} #[derive(Copy)] struct B{x:u8} fn f()->Result<u8,A>{Ok(1)} fn g()->Result<u8,B>{let v=f()?; Ok(v)} fn main(){}
#[derive(Copy)] struct A{x:u8} #[derive(Copy)] struct B{x:u8} fn f(x:Result<u8,A>,y:Result<u8,B>)->bool{x==y} fn main(){}
#[derive(Copy)] struct A{x:u8} #[derive(Copy)] struct B{y:u8} fn f()->Result<A,B> ensures match result {Ok(x)=>true,Err(e)=>e.x==0} {Err(B{y:0})} fn main(){}
#[derive(Copy)] struct A{x:u8} #[derive(Copy)] struct B{y:u8} fn f()->Result<A,B> ensures match result {Ok(x)=>true,Err(e)=>x.x==0} {Err(B{y:0})} fn main(){}
mod a; fn f()->Result<u8,a::Hidden>{Ok(1)} fn main(){} #file a #[derive(Copy)] struct Hidden{x:u8}
mod a; fn main(){let x=a::LIMIT;} #file a fn f(){} #spec a const LIMIT:u32=1;
mod a; fn main(){let x=a::OTHER;} #file a fn f(){} #spec a pub const LIMIT:u32=1;
mod a; fn main(){let x=a::test(1);} #file a fn f(){} #spec a pub spec fn test(x:u32)->bool{x==1}
mod a; fn f() ensures a::test(1) {} fn main(){} #file a fn g(){} #spec a spec fn test(x:u32)->bool{x==1}
#[derive(Copy)] struct A{x:[u8;3]} fn f(a:&mut [u8], b:&[u8]){} fn main(){let mut r=A{x:[0;3]}; f(&mut r.x[0..1],&r.x[2..3]);}
#[derive(Copy)] struct A{x:[u8;3]} fn f(a:&mut [u8]){} fn g(r:&A){f(&mut r.x[0..1]);} fn main(){}
#[derive(Copy)] struct A{x:[u8;3]} fn f(a:&[u8;3]){} fn g(r:&A){f(&r.x[0..1]);} fn main(){}
#[derive(Copy)] struct A{x:[u8;3]} fn f(a:&[u32]){} fn g(r:&A){f(&r.x[0..1]);} fn main(){}
#[derive(Copy)] struct A{x:[u8;3]} fn f(a:&mut [u8]){} fn g(r:&mut A){f(&r.x[0..1]);} fn main(){}
#[derive(Copy)] struct A{x:[u8;3]} fn f(a:&mut [u8]){} fn g(r:&mut A){f(&mut r.x[true..1]);} fn main(){}
#[derive(Copy)] struct A{x:[u8;3],y:[u8;2]} fn f(a:&mut [u8], b:&[u8]){} fn g(r:&mut A){f(&mut r.x,&r.y[r.x[0] as usize..1]);} fn main(){}
mod a; fn main(){let x:[u8;1]=a::ARR;} #file a fn f(){} #spec a pub const ARR:[u8;2]=[1,2];
mod a; fn main(){let x:[u8;2]=a::ARR;} #file a fn f(){} #spec a pub const ARR:[u32;2]=[1,2];
mod a; fn main(){let x=a::ARR;} #file a fn f(){} #spec a const ARR:[u8;2]=[1,2];
BAD
echo 'Inline arrays, disjoint field ranges, public models and Copy and affine errors passed 10 traps and 65 refusals.'
