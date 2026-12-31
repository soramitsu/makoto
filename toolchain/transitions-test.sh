#!/bin/sh
set -eu
compiler=$1
checked=$2
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-transitions.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Scalar transition regression failed (%s)\n' "$1" >&2; exit 1; }
cat > "$tmp/source" <<'MKT'
mod api;
fn main() {
    let mut a=3usize;
    let r=api::advance(&mut a);
    assert a==4 && r==4;
    let flag=api::select(false);
    assert flag==42;
    let mut b=3u8;
    let mut c=4u32;
    let mut d=5u64;
    let mut e=true;
    let mut f:i64=-1;
    let mut g=7u128;
    let ok=api::step(&mut b,&mut c,&mut d,&mut e,&mut f,&mut g);
    assert ok && b==4 && c==5 && d==6 && !e && f==0 && g==8;
}

#file api
pub fn advance(c:&mut usize)->usize { c += 1; c }
pub fn select(b:bool)->u64 { if b { 1 } else { 42 } }
pub fn step(b:&mut u8,c:&mut u32,d:&mut u64,e:&mut bool,f:&mut i64,g:&mut u128)->bool {
    b += 1;
    c += 1;
    d += 1;
    e = !e;
    f += 1;
    g += 1;
    true
}

#spec api
pub fn advance(c:&mut usize)->usize
    requires c < 99
    ensures c == old(c)+1 && result == c;
pub fn select(b:bool)->u64
    ensures !b ==> result == 42;
pub fn step(b:&mut u8,c:&mut u32,d:&mut u64,e:&mut bool,f:&mut i64,g:&mut u128)->bool
    requires b == 3 && c == 4 && d == 5 && e && f == -1 && g == 7
    ensures result && b > old(b) && c > old(c) && d > old(d) && e != old(e)
    ensures f > old(f) && g > old(g);
example advance(3 => 4) == 4;
example advance(3 => 5) != 5;
example select(false) == 42;
example select(false) != 41;
example step(3 => 4,4 => 5,5 => 6,true => false,-1 => 0,7 => 8) == true;
example step(3 => 4,4 => 5,5 => 6,true => true,-1 => 0,7 => 8) != true;
MKT
compile() {
    "$1" < "$2" > "$tmp/prog.c" || fail "$2"
    cc -std=c11 -O1 -Werror=return-type "$tmp/prog.c" -o "$tmp/runtime"
}
for tool in "$compiler" "$checked"; do
    compile "$tool" "$tmp/source"
    "$tmp/runtime" || fail "$tool"
done
total=6
examples() {
    [ "$(grep -c '^m_bool admitted=1;' "$tmp/prog.c")" -eq "$total" ] || fail 'generated transitions'
    cc -std=c11 -O1 -DMAKOTO_TEST -Werror=return-type "$tmp/prog.c" -o "$tmp/examples"
}
examples
"$tmp/examples" || fail 'original examples'
mutate() {
    sed "$1" "$tmp/source" > "$tmp/mutant"
    if cmp -s "$tmp/source" "$tmp/mutant"; then fail "$1 absent"; fi
}
trap_case() {
    mutate "$2"
    compile "$checked" "$tmp/mutant"
    if [ "$1" = examples ]; then examples; fi
    code=0
    "$tmp/$1" > "$tmp/out" 2> "$tmp/err" || code=$?
    [ "$code" -eq 101 ] || fail "$2"
}
trap_case examples 's/advance(3 => 4)/advance(3 => 5)/'
trap_case examples 's/advance(3 => 5) != 5/advance(3 => 4) != 4/'
trap_case examples 's/select(false) == 42/select(false) == 41/'
trap_case examples 's/3 => 4,4 => 5/3 => 4,4 => 4/'
trap_case examples 's/advance(3 => 4) == 4/advance(99 => 100) == 100/'
trap_case runtime 's/c += 1; c/c += 2; c/'
trap_case runtime 's/e = !e;/e = e;/'
while read -r rule; do
    mutate "$rule"
    code=0
    "$checked" < "$tmp/mutant" > "$tmp/prog.c" 2> "$tmp/err" || code=$?
    [ "$code" -eq 1 ] || fail "$rule"
done <<'BAD'
s/advance(3 => 4)/advance(3)/
s/advance(3 => 4)/advance(3 => 4u8)/
s/advance(3 => 4)/advance(3i64 => 4)/
s/advance(3 => 4)/advance(3 => c)/
s/advance(3 => 4)/advance(3 => 4 => 5)/
s/advance(3 => 4)/advance(3 => -1)/
s/step(3 => 4/step(3 => 256/
s/true => false/true => 0/
s/-1 => 0/-1 => 0u64/
s/7 => 8/7 => true/
s/select(false) == 42/select(0) == 42/
s/old(c)+1/old(c+1)/
s/requires c < 99/requires old(c) < 99/
BAD
cat > "$tmp/source" <<'MKT'
mod api;
fn main() {
    let count=api::finish(api::prepare(13));
    assert count==13;
    let mut fault=api::empty();
    let n=api::mark(b"abc",&mut fault);
    assert n==3 && fault.pos==3;
}
#file api
pub fn prepare(size:usize)->State{ State{size:size,marks:[0;3]} }
pub fn finish(x:State)->usize{x.size}
pub fn empty()->Fault { Fault{pos:0} }
pub fn mark(data:&[u8],fault:&mut Fault)->usize { fault.pos=data.len(); fault.pos }
#spec api
pub struct State { pub size:usize, pub marks:[usize;3] }
#[derive(Copy)] pub struct Fault { pub pos:usize }
pub spec fn fresh(n:usize)->State{State{size:n,marks:[0;3]}}
pub fn prepare(size:usize)->State ensures result.size==size;
pub fn finish(x:State)->usize ensures result==x.size;
pub fn empty()->Fault ensures result.pos==0;
pub fn mark(data:&[u8],fault:&mut Fault)->usize
    requires fault.pos==0
    ensures fault.pos == data.len() && result == fault.pos;
example prepare(13) == fresh(13);
example prepare(13) != fresh(14);
example finish(fresh(13)) == 13;
example finish(fresh(13)) != 14;
example empty() == Fault{pos:0};
example empty() != Fault{pos:1};
example mark(b"abc",Fault{pos:0} => Fault{pos:3}) == 3;
example mark(b"abc",Fault{pos:0} => Fault{pos:2}) != 2;
MKT
for tool in "$compiler" "$checked"; do
    compile "$tool" "$tmp/source"
    "$tmp/runtime" || fail "$tool record state"
done
total=8
examples
"$tmp/examples" || fail 'owned states'
trap_case examples 's/finish(fresh(13)) == 13/finish(fresh(13)) == 12/'
trap_case examples 's/Fault{pos:3}) == 3/Fault{pos:2}) == 3/'
while read -r rule; do
    mutate "$rule"
    code=0
    "$checked" < "$tmp/mutant" > "$tmp/prog.c" 2> "$tmp/err" || code=$?
    [ "$code" -eq 1 ] || fail "$rule"
done <<'BAD'
s/finish(fresh(13)) == 13/finish(x) == 13/
s/finish(fresh(13)) == 13/finish(fresh(x.size)) == 13/
s/finish(fresh(13)) == 13/finish(prepare(13)) == 13/
s/finish(fresh(13)) == 13/finish(Fault{pos:13}) == 13/
s/Fault{pos:0} => Fault{pos:3}/Fault{pos:3}/
s/Fault{pos:0} => Fault{pos:3}/Fault{pos:0} => fresh(3)/
BAD
cat > "$tmp/source" <<'MKT'
mod a; mod b;
use a::Point;
fn origin(p:Point) -> u8 { p.x }
fn bump(p:b::Point) -> u32 { p.x + 1 }
fn read(p:&Point) -> u8 { p.x }
fn main() {
    let v=a::make(3);
    let w=b::make(10);
    assert origin(v)==3 && bump(w)==11 && read(&v)==3;
}
#file a
// #file b
pub fn make(x:u8)->Point { Point{x:x} }
#file b
pub fn make(x:u32)->Point { Point{x:x} }
#spec a
#[derive(Copy)] pub struct Point {pub x:u8}
pub fn make(x:u8)->Point ensures result.x == x;
example make(2)==Point{x:2};
example make(3)!=Point{x:2};
#spec b
/* #file a */ #[derive(Copy)] pub struct Point {pub x:u32}
pub fn make(x:u32)->Point ensures result.x == x;
example make(2)==Point{x:2};
example make(3)!=Point{x:2};
MKT
for tool in "$compiler" "$checked"; do
    compile "$tool" "$tmp/source"
    "$tmp/runtime" || fail "$tool record scope"
done
total=4
examples
"$tmp/examples" || fail 'same-name records'
while read -r rule; do
    mutate "$rule"
    for tool in "$compiler" "$checked"; do
        code=0
        "$tool" < "$tmp/mutant" > "$tmp/prog.c" 2> "$tmp/err" || code=$?
        [ "$code" -eq 1 ] || fail "$rule"
    done
done <<'BAD'
s/use a::Point;/\/\* use a::Point; \*\//
s/pub x:u8/x:u8/
s/pub x:u32/x:u32/
s/let w=b::make/let w=a::make/
s/bump(w)/bump(v)/
s/p:b::Point/p:a::Point/
BAD
echo 'Scalar snapshots, record scopes and closed transitions passed 18 examples, 9 runtime traps and 25 refusals.'
