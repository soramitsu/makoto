#!/bin/sh
set -eu
seed=$1
checked=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-forward.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Forward declaration regression failed (%s)\n' "$1" >&2; exit 1; }
build() {
    "$tool" <"$1" >"$work/test.c" || fail "$1"
    cc -std=c11 -Werror=return-type -O1 "$work/test.c" -o "$work/test"
}
trap_case() {
    sed "$2" "$work/$1" >"$work/mutant"
    if cmp -s "$work/mutant" "$work/$1"; then fail "$2 absent"; fi
    build "$work/mutant"
    code=0
    "$work/test" >"$work/out" 2>"$work/err" || code=$?
    [ "$code" -eq 101 ] || fail "$2 missed"
}
refuse() {
    code=0
    "$tool" <"$work/bad" >"$work/bad.c" 2>"$work/err" || code=$?
    [ "$code" -eq 1 ] || fail "unexpected status $code for $1"
}
reject() { printf '%s\n' "$2" >"$work/bad"; refuse "$1"; }
mutant() {
    sed "$2" "$work/$1" >"$work/bad"
    if cmp -s "$work/bad" "$work/$1"; then fail "$2 absent"; fi
    refuse "$2"
}
cat > "$work/forward" <<'MKT'
#[derive(Copy)] struct Outer { middle: Middle, tag: u8 }
#[derive(Copy)] struct Middle { leaf: Leaf }
#[derive(Copy)] struct Leaf { value: u32 }
fn sample() -> Outer { Outer{middle:Middle{leaf:Leaf{value:9}},tag:1} }
fn main(){let v=sample();assert v.middle.leaf.value == 9 && v.tag == 1;}
MKT
cat > "$work/names" <<'MKT'
mod a;
mod b;
mod c;
use b::shared;
fn main() { assert shared() == 2 && c::third() == 2 && a::first() == 1; }
#file a
fn shared() -> u8 { 1 }
pub fn first() -> u8 { shared() }
#file b
pub fn shared() -> u8 { 2 }
#file c
use b::shared;
pub fn third() -> u8 { shared() }
MKT
cat > "$work/transfer" <<'MKT'
struct Cursor { value: usize }
fn finish(x: Cursor) -> usize { x.value }
fn run() -> usize { let mut c = Cursor{value:6}; c.value += 2; finish(c) }
fn main() { assert run() == 8; }
MKT
cat > "$work/shapes" <<'MKT'
#[derive(Copy)] struct Sample { flags: [bool; 3], index: [usize; 3] }
fn read(flags: &[bool]) -> bool
    ensures result ==> flags.len() > 0
{
   flags.len() != 0 && flags[0]
}
fn nested(flags: &[bool]) -> bool { read(&flags[1..3]) }
fn set(a: &mut [usize; 3]) { a[1] += 42; }
fn get(a: &[usize; 3]) -> usize { a[1] }
fn change(a: &mut [usize; 3]) -> usize { set(&mut a); get(&a) }
fn main() {
   let mut flags = [false; 3];
   flags[1] = true;
   assert nested(&flags);
   let mut sample = Sample { flags: flags, index: [0usize; 3] };
   assert read(&sample.flags[1..2]) && !read(&sample.flags);
   let m = change(&mut sample.index);
   assert m == 42 && sample.index[1] == 42;
}
MKT
cat > "$work/arith" <<'MKT'
struct Sized { width: u32 }
fn main() {
    let mut rest: u64 = 234;
    rest /= 10;
    rest %= 10;
    rest *= 3;
    assert rest == 9;
    let mut signed: i64 = -11;
    signed /= 2;
    signed %= 3;
    assert signed == -2;
    let mut box_a = Sized { width: 8 };
    box_a.width *= 4;
    assert box_a.width == 32;
    let mut arr = [11u16; 4];
    arr[1] *= 4;
    arr[1] /= 2;
    arr[1] %= 20;
    assert arr[1] == 2;
}
MKT
cat > "$work/capture" <<'MKT'
mod test;
fn main() { let candidate = test::make(); assert candidate != None; }
#file test
pub fn make() -> Option<[u8; 3]> { Some([2u8; 3]) }
#spec test
spec fn check_bytes(key: [u8; 3]) -> bool { key[0] == 2 && key[2] == 2 }
pub fn make() -> Option<[u8; 3]>
    ensures match result {
        Some(k) => check_bytes(k),
        None => false,
    };
MKT
cat > "$work/if-array" <<'MKT'
fn read(v:&[u8;3]) -> u8 { v[0]+v[1]+v[2] }
fn sum(present: bool) -> u8 {
    let marker = [if present { 1u8 } else { 0u8 }, 4, if present { 8 } else { 6 }];
    let tag = [if present { 1 } else { 7u8 }];
    read(&marker)+tag[0]
}
fn main(){assert sum(true)==14 && sum(false)==17;}
MKT
cat > "$work/cross" <<'MKT'
mod parent;
mod child;
fn main() { assert parent::read() == 42; }
#file parent
use child::Middle;
#[derive(Copy)] struct Root { left: Middle, right: Middle }
pub fn read() -> u32 {
    let node = Root { left: child::build(), right: child::build() };
    node.left.leaf.value + node.right.leaf.value
}
#file child
#[derive(Copy)] pub struct Middle { pub leaf: Leaf }
#[derive(Copy)] pub struct Leaf { pub value: u32 }
pub fn build() -> Middle { Middle { leaf: Leaf { value: 21 } } }
MKT
sed '/assert /d' "$work/arith" >"$work/arithmetic"
for tool in "$seed" "$checked"; do
    for n in forward names transfer shapes arith capture cross if-array; do
        build "$work/$n"
        "$work/test" || fail "$n"
    done
    trap_case shapes 's/flags\[1\.\.3\]/flags[1..4]/'
    trap_case shapes 's/sample.flags\[1\.\.2\]/sample.flags[2..1]/'
    trap_case shapes 's/flags\[0\]/flags[4]/'
    trap_case arithmetic 's/rest \/= 10/rest \/= 0/'
    trap_case arithmetic 's/signed %= 3/signed %= 0/'
    trap_case arithmetic 's/arr\[1\] \*= 4/arr[1] *= 65535/'
    trap_case arithmetic 's/box_a.width \*= 4/box_a.width *= 4294967295/'
    trap_case arithmetic 's/-11/-9223372036854775808/;s/signed \/= 2/signed \/= -1/'
    trap_case arithmetic 's/-11/-9223372036854775808/;s/signed \/= 2/signed %= -1/'
    mutant names 's/pub fn shared/fn shared/'
    mutant names 's/use b::shared;/use a::shared;/'
    mutant names 's/use b::shared;/use b::shared; use b::shared;/'
    mutant names 's/use b::shared;/use a::first; use b::first;/'
    mutant names 's/use b::shared;/use b::missing;/'
    mutant names 's/use b::shared;/use b::shared; fn shared()->u8{3}/'
    mutant cross 's/pub value: u32/value: u32/'
    mutant cross 's/pub struct Middle/struct Middle/'
    mutant cross 's/#\[derive(Copy)\] pub struct Leaf/pub struct Leaf/'
    mutant forward 's/leaf: Leaf/leaf: Outer/'
    mutant forward 's/leaf: Leaf/leaf: Middle/'
    mutant if-array 's/0u8/0u32/'
    mutant if-array 's/4, if/4u16, if/'
    mutant if-array 's/\[u8;3\]/[u8;2]/'
    mutant transfer 's/finish(c)/let n = finish(c); n + c.value/'
    mutant transfer 's/finish(c)/let n = finish(c); finish(c)/'
    mutant transfer 's/finish(c)/if true { finish(c) } else { 0 }/'
    mutant transfer 's/finish(c)/finish(c,c)/;s/finish(x: Cursor)/finish(x: Cursor,y: Cursor)/'
    mutant shapes 's/\&mut \[usize; 3\]/\&mut [usize; 2]/'
    mutant shapes 's/\&\[usize; 3\]/\&[usize; 2]/'
    mutant shapes 's/get(\&a)/get(\&a[0..3])/'
    mutant shapes 's/\&mut \[usize; 3\]/\&mut [usize]/'
    mutant shapes 's/\&\[bool\]/\&[u8]/'
    mutant shapes 's/\&\[bool\]/\&mut [bool]/'
    mutant shapes 's/flags.len() != 0/flags[0] = true; flags.len() != 0/'
    mutant shapes 's/nested(\&flags)/nested(\&mut flags)/'
    mutant shapes 's/read(\&sample.flags)/read(\&sample.index)/'
    mutant arith 's/rest \/= 10/rest \/= 10u8/'
    mutant arith 's/let mut rest/let rest/'
    reject flag_return 'fn r(x:&[bool])->&[bool]{&x} fn main(){}'
    reject stored_flag 'struct S { bits: &[bool] } fn main(){}'
    reject escaped_flag 'fn main(){let mut x=[true;3];let a:&[bool]=&x;x[0]=false;}'
    reject bool_math 'fn main(){let mut x=true;x*=true;}'
    reject owner 'struct A{x:u8} fn use_a(x:A){} fn run(c:&A){use_a(c)} fn main(){}'
    reject too_deep '#[derive(Copy)] struct A{x:B} #[derive(Copy)] struct B{x:C} #[derive(Copy)] struct C{x:D} #[derive(Copy)] struct D{x:E} #[derive(Copy)] struct E{x:F} #[derive(Copy)] struct F{x:G} #[derive(Copy)] struct G{x:H} #[derive(Copy)] struct H{x:I} #[derive(Copy)] struct I{x:u8} fn main(){}'
    reject too_large '#[derive(Copy)] struct A{x:B,y:B} #[derive(Copy)] struct B{x:C} #[derive(Copy)] struct C{x:[u8;32768]} fn main(){}'
    reject dynamic_zero 'fn fixed(a:&[usize;0]){} fn f(a:&[usize]){fixed(&a);} fn main(){}'
    reject alias 'fn f(a:&mut [usize;2],b:&[usize;2]){} fn main(){let mut z=[1usize;2];f(&mut z,&z);}'
done
tool=$checked
mutant capture 's/key: \[u8; 3\]/key: [u8; 4]/'
mutant capture 's/key: \[u8; 3\]/key: [u32; 3]/'
trap_case capture 's/key\[0\] == 2/key[0] == 3/'
printf '%s\n' 'Forward records, imports, scalar updates and array shapes passed in both modes.'
