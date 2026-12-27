#!/bin/sh
set -eu
compiler=$1
package=$2
checked=$3
catalog=$4
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-projection.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Projection regression failed (%s)\n' "$1" >&2; exit 1; }
build() {
    "$tool" < "$1" > "$tmp/test.c" || fail "$1"
    shift
    cc -std=c11 -O1 -Werror=return-type "$@" "$tmp/test.c" -o "$tmp/test"
}
source_package() {
    "$package" lock "$catalog/$1" > "$tmp/pin"
    "$package" locked "$catalog/$1" "$tmp/pin" > "$tmp/$2"
}
exercise() {
    source_package "$1" "$1"
    [ "$(grep -c '^#\[test\]' "$tmp/$1")" = "$2" ] || fail "$1 test count"
    for tool in "$compiler" "$checked"; do
        build "$tmp/$1" -DMAKOTO_TEST
        "$tmp/test" || fail "$1"
    done
}
exercise blake3 2
exercise ed25519 2
exercise bech32 3
exercise sha3 5
exercise percent_encoding 6

# Each counterexample changes a different field projection. The captured
# record in the last case must be in scope inside the bounded quantifier.
fault() {
    sed "$1" "$tmp/ed25519" > "$tmp/changed"
    if cmp -s "$tmp/changed" "$tmp/ed25519"; then fail "$1 mutation"; fi
    tool=$checked
    build "$tmp/changed" -DMAKOTO_TEST
    code=0
    "$tmp/test" > "$tmp/out" 2> "$tmp/error" || code=$?
    [ "$code" = 101 ] || fail "$1 missed contract failure"
}
fault 's/result.r == r/result.r != r/'
fault 's/result.s\[i\] == bytes\[32 + i\]/result.s[i] != bytes[32 + i]/'
fault 's/sig.r\[i\] == bytes\[i\]/sig.r[i] != bytes[i]/'

# The unchanged conformance driver expects exactly 620 records. Repeat
# two empty-data vectors and two invalid human-readable prefixes.
{
    echo 'mod bech32_checksum;'
    cat "$catalog/bech32/conformance/driver.mkt"
    sed -n '/^#file /,$p' "$tmp/bech32"
} > "$tmp/checksum"
i=0
while [ "$i" -lt 155 ]; do
    printf '\000\001a\000\000\001\010\000a12uel5l\012\034\031\037\024\037'
    printf '\001\001a\000\000\001\010\000a1lqfn3a\037\000\011\023\021\035'
    printf '\000\000\000\000\000'
    printf '\001\001\040\000\000\000'
    i=$((i+1))
done > "$tmp/vectors"
for tool in "$compiler" "$checked"; do
    build "$tmp/checksum"
    [ "$("$tmp/test" < "$tmp/vectors")" = 620 ] || fail 'checksum vectors'
done

# Byte-for-byte encoding expectations for each of the driver's six ASCII
# sets, followed by mixed input and both positions of a hex digit.
awk '
function digit(n) { return n < 10 ? n+48 : n+55 }
function hexvalue(n) {
    if (n >= 48 && n <= 57) return n-48
    if (n >= 65 && n <= 70) return n-55
    if (n >= 97 && n <= 102) return n-87
    return -1
}
BEGIN {
    for (set=1;set<=6;set++) {
        for (i=0;i<256;i++) {
            control = i < 32 || i == 127
            strict = !((i>=48 && i<=57) || (i>=65 && i<=90) || (i>=97 && i<=122))
            custom = (control && i!=0) || i==37 || i==47 || i==43
            component = strict && i!=45 && i!=46 && i!=95 && i!=126
            encode = i >= 128 || (set==2 && control) || (set==3 && strict) || (set==4 && custom) || (set==5 && !custom) || (set==6 && component)
            if (encode) printf "37 %d %d ",digit(int(i/16)),digit(i%16)
            else printf "%d ",i
        }
        printf "\n"
    }
    print "43 43 37 65 37 81 49 37 52 97 37 70 70 255 0 37 97 37 "
    for (high=1;high>=0;high--) {
        for (i=0;i<256;i++) {
            n=hexvalue(i)
            if (n>=0) printf "%d 33 ",(high ? n*16 : n)
            else if (high) printf "37 %d 48 33 ",i
            else printf "37 48 %d 33 ",i
        }
        printf "\n"
    }
}' > "$tmp/bytes"
source_package percent_encoding/conformance percent
for tool in "$compiler" "$checked"; do
    build "$tmp/percent"
    "$tmp/test" > "$tmp/out"
    cmp "$tmp/bytes" "$tmp/out"
done

# Both modes must agree across the full corpus including unsigned
# extrema and the absolute value of the most negative signed integer.
exercise itoa 2
source_package itoa/conformance format
tool=$compiler
build "$tmp/format"
"$tmp/test" > "$tmp/ordinary"
tool=$checked
build "$tmp/format"
"$tmp/test" > "$tmp/out"
cmp "$tmp/ordinary" "$tmp/out"
awk '{
    line=""
    for(i=1;i<=NF;i++) {
        if (!($i>=48 && $i<=57) && !(i==1 && $i==45)) exit 1
        line=line sprintf("%c",$i)
    }
    if (NR==309 || NR==310 || NR==311 || NR==312 || NR==363 || NR==364) print line
} END { if (NR!=364) exit 1 }' "$tmp/out" > "$tmp/extrema"
cmp - "$tmp/extrema" <<'EXPECTED'
9223372036854775808
-9223372036854775808
170141183460469231731687303715884105728
-170141183460469231731687303715884105728
340282366920938463463374607431768211455
-1
EXPECTED

cat > "$tmp/source" <<'MKT'
#[derive(Copy)]
struct B { words: [u32; 2], data: [u8; 2] }
enum Mode { One, Two, Three }
fn code(k: Mode) -> u8 {
    8 ^ match k { Mode::Two => 2, Mode::One => 1, _ => 3 }
}
fn pick(src: Option<[u8; 2]>) -> u8 {
    let mut data = match src { Some(data) => data, None => [7, 8] };
    data[0] += 1;
    data[0]
}
fn build(a: &[u32; 2], b: &mut [u8; 2]) -> B {
    let result_data = B { data: b, words: a };
    b[0] = 66;
    result_data
}
fn main() {
    let a = [1u32, 2];
    let mut b = [3u8, 4];
    let obj = build(&a, &mut b);
    let words = [obj.words[0], obj.words[1]];
    assert words[1] == 2 && obj.data[0] == 3 && b[0] == 66;
    let input: Option<[u8; 2]> = Some(b);
    assert pick(input) == 67 && pick(None) == 8;
    assert input == Some(b);
    assert code(Mode::One) == 9 && code(Mode::Two) == 10 && code(Mode::Three) == 11;
}
MKT
for tool in "$compiler" "$checked"; do
    build "$tmp/source"
    "$tmp/test"
done

while read -r source; do
    for tool in "$compiler" "$checked"; do
        code=0
        printf '%s\n' "$source" | "$tool" > "$tmp/rejected.c" 2> "$tmp/error" || code=$?
        [ "$code" -eq 1 ] || fail "$source"
    done
done <<'BAD'
struct A{x:u8} struct B{y:u8} fn f(x:&A) -> u8 { x.y } fn main() {}
struct A{x:u8} struct B{y:u8} fn f(x:&A) -> u8 { x.x.y } fn main() {}
struct A{x:u8} struct B{y:[u8;2]} fn f(x:&A) -> u8 { x.y[0] } fn main() {}
struct A{x:u8} struct B{y:[u8;2]} fn f(x:&A) -> usize { x.y.len() } fn main() {}
struct A{x:u8} struct B{y:[u8;2]} fn f(x:&A) { assert x.y == b"ab"; } fn main() {}
struct A{x:u8} struct B{y:[u8;2]} fn read(b:&[u8]) {} fn f(x:&A) { read(&x.y); } fn main() {}
struct A{x:u8} struct B{y:[u8;2]} fn write(b:&mut [u8]) {} fn f(x:&mut A) { write(&mut x.y); } fn main() {}
struct A{x:u8} struct B{y:[u8;2]} fn f(x:&mut A) { x.y = [1,2]; } fn main() {}
struct A{x:u8} struct B{y:[u8;2]} fn f(x:&mut A) { x.y[1] = 3; } fn main() {}
struct A{x:u8} struct B{y:[u8;2]} fn f(x:&mut A) ensures old(x).y[0] == 7 {} fn main() {}
struct A{x:u8} struct B{y:[u8;2]} fn f() -> A ensures result.y == b"aa" { A{x:0} } fn main() {}
struct A{x:u8} struct B{y:[u8;2]} fn f() -> A ensures result.y[0] == 0 { A{x:0} } fn main() {}
struct A{x:u8} struct B{y:[u8;2]} fn f() -> A { A{y:[0,0]} } fn main() {}
struct A{x:u8} struct B{y:[u8;2]} fn take(x:A) {} fn f() { take(A{y:[0,0]}); } fn main() {}
struct A{x:u8} struct B{y:[u8;2]} fn f(x:&A) -> A { x } fn main() {}
struct A{x:u8} struct B{y:A} fn f(x:&B) -> A { x.y } fn main() {}
struct A{x:u8} struct B{y:A} fn f(x:&mut B) -> A { x.y } fn main() {}
struct A{x:u8} struct B{y:A} fn consume(a:A) {} fn f(x:&B) { consume(x.y); } fn main() {}
struct A{x:u8} struct B{y:A} fn f(x:&B) { let y = x.y; } fn main() {}
struct A{x:u8} struct B{y:A} fn f(x:&mut B) { x.y = x.y; } fn main() {}
struct A{x:u8} struct B{y:A} fn consume(a:A) {} fn f(x:&B) { consume(x.y.x); } fn main() {}
struct A{x:u8} struct B{y:A} fn consume(a:&mut A) {} fn f(x:&B) { consume(&mut x.y); } fn main() {}
#[derive(Copy)] struct A{x:[u8;2]} fn f(v:&[u8]) -> A { A{x:v} } fn main() {}
#[derive(Copy)] struct A{x:[u8;2]} fn f(v:&[u8;3]) -> A { A{x:v} } fn main() {}
#[derive(Copy)] struct A{x:[u8;2]} fn f(v:&[u8;2]) -> A ensures result.y == v { A{x:v} } fn main() {}
#[derive(Copy)] struct A{x:[u8;2]} fn f(v:&[u8;2]) -> Option<A> ensures match result { Some(y) => forall |i in 0..2| y.u[i] == v[i], None => false, } { Some(A{x:v}) } fn main() {}
#[derive(Copy)] struct A{x:[u8;2]} fn f(v:&[u8;2]) -> Option<A> ensures match result { Some(y) => true, None => forall |i in 0..2| y.x[i] == v[i], } { Some(A{x:v}) } fn main() {}
fn main() { let x:[u8;2] = [1,2]; let y = [x[1],3u32]; }
fn f(x:Option<[u8;2]>) { let y:[u8;3] = match x {Some(t)=>t,None=>[0,0,0]}; } fn main() {}
fn f(x:Option<[u8;2]>) { let y = match x {Some(t)=>t,None=>[0,0,0]}; } fn main() {}
fn f(x:Option<[u8;2]>) { let y = match x {Some(t)=>t,None=>t}; } fn main() {}
fn f(x:Option<u8>) { let y = match x {Some(y)=>y,None=>y}; } fn main() {}
enum A{X,Y} enum B{X,Y} fn f(x:A)->u8 { 1 ^ match x { A::X => 1, B::Y => 2 } } fn main() {}
enum A{X,Y} fn f(x:A)->u8 { 1 ^ match x { A::X => 1, A::X => 2 } } fn main() {}
enum A{X,Y} fn f(x:A)->u8 { 1 ^ match x { A::X => 1 } } fn main() {}
enum A{X,Y} fn f(x:A)->u8 { 1 ^ match x { A::X => 1, A::Z => 2 } } fn main() {}
enum A{X,Y} fn f(x:A)->u8 { 1 ^ match x { _ => 1, A::X => 2 } } fn main() {}
enum A{X,Y} fn f(x:A)->u8 { 1 ^ match x { A::X => 1, A::Y => 2, _ => 0 } } fn main() {}
enum A{X,Y} fn f(x:A)->u8 { match x { _ => 1, A::X => 2 } } fn main() {}
enum A{X,Y} fn f(x:A)->u8 { match x { A::X => 1, A::Y => 2, _ => 0 } } fn main() {}
BAD
echo 'Six packages and 364 itoa rows passed in both modes, 3 false contracts trapped and 40 invalid programs were rejected'
