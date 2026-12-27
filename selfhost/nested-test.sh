#!/bin/sh
set -eu
compiler=$1
package=$2
checked=$3
catalog=$4
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-nested.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'nested record regression failed (%s)\n' "$1" >&2; exit 1; }
build() {
    "$1" < "$2" > "$tmp/test.c" || fail "$2"
    cc -std=c11 -O1 -Werror=return-type -DMAKOTO_TEST "$tmp/test.c" -o "$tmp/test"
}
exercise() {
    for tool in "$compiler" "$checked"; do
        build "$tool" "$1"
        "$tmp/test" || fail "$1"
    done
}
for name in ghash blake2 chacha20poly1305; do
    "$package" source "$catalog/$name" > "$tmp/$name"
    exercise "$tmp/$name"
done
[ "$(grep -c '^#\[test\]' "$tmp/chacha20poly1305")" -eq 8 ] || fail 'combined test count'
[ "$(grep -c 'm_bool admitted=' "$tmp/test.c")" -eq 14 ] || fail 'contract examples'
[ "$(grep -c '^#\[test\]' "$tmp/blake2")" -eq 10 ] || fail 'streaming test count'

# The existing conformance packages use the public functions via local
# path dependencies. Check the original data and stream entry points.
"$package" source "$catalog/ghash/conformance" > "$tmp/ghash-vectors"
[ "$(grep -c '^#\[test\]' "$tmp/ghash-vectors")" -eq 1 ] || fail 'vector test count'
exercise "$tmp/ghash-vectors"
"$package" source "$catalog/blake2/conformance" > "$tmp/blake-vectors"
for mode in regular checked; do
    tool=$compiler
    if [ "$mode" = checked ]; then tool=$checked; fi
    "$tool" < "$tmp/ghash-vectors" > "$tmp/main.c" || fail 'ghash program'
    cc -std=c11 -O2 -Werror=return-type "$tmp/main.c" -o "$tmp/run"
    i=0
    while [ "$i" -lt 24 ]; do
        printf '%b' "\\0$(printf '%03o' "$i")" | "$tmp/run"
        i=$((i + 1))
    done > "$tmp/ghash-$mode"
    awk '
        NF != 16 { exit 1 }
        { for (i = 1; i <= NF; ++i) if ($i !~ /^[0-9]+$/ || $i > 255) exit 1 }
        END { if (NR != 384) exit 1 }
    ' "$tmp/ghash-$mode" || fail 'ghash batches'
    "$tool" < "$tmp/blake-vectors" > "$tmp/main.c" || fail 'blake2 program'
    cc -std=c11 -O2 -Werror=return-type "$tmp/main.c" -o "$tmp/run"
    printf '\000' | "$tmp/run" > "$tmp/blake-$mode"
    printf '\001' | "$tmp/run" > "$tmp/chunks"
    [ "$(wc -l < "$tmp/chunks")" -eq 32 ] || fail 'digest length'
    cmp "$tmp/blake-$mode" "$tmp/chunks" || fail 'streaming update'
done
cmp "$tmp/ghash-regular" "$tmp/ghash-checked" || fail 'batch disagreement'
cmp "$tmp/blake-regular" "$tmp/blake-checked" || fail 'streaming disagreement'

cat > "$tmp/direct" <<'MK'
mod left;
mod right;
#[derive(Copy)]
struct Packet { payload:left::Word, marker:u32 }
fn fetch() -> u32 { 77 }
fn change(p: &mut Packet)
    ensures p.payload.tag == old(p).payload.tag + 1
    ensures p.payload.data[0] == old(p).payload.data[1] && p.marker == old(p).marker
{
    left::bump(&mut p.payload);
    p.payload.data[0] = p.payload.data[1];
}
fn read(p:&Packet) -> u32 { p.payload.tag }
fn main() {
    let mut frame = Packet { payload: left::Word { tag: 1, data: [2,3] }, marker: 4 };
    let saved = frame;
    let inner = frame.payload;
    let bytes = frame.payload.data;
    change(&mut frame);
    assert frame != saved && read(&frame) == 2;
    assert saved.payload.tag == 1 && inner.tag == 1;
    assert bytes == saved.payload.data && frame.payload.data != bytes;
    assert frame.payload.data.len() == 2 && frame.payload.data[0] == 3;
    let other = right::Word { tag: 5 };
    assert right::read(&other) == 5;
    assert fetch() == 77 && left::fetch() == 10 && right::fetch() == 20;
}
#file left
#[derive(Copy)] pub struct Word { pub tag:u32, pub data:[u8;2] }
pub fn bump(p:&mut Word) { p.tag += 1; }
pub fn fetch() -> u32 { 10 }
#file right
#[derive(Copy)] pub struct Word { pub tag:u32 }
pub fn read(p:&Word) -> u32 { p.tag }
pub fn fetch() -> u32 { 20 }
MK
exercise "$tmp/direct"

trap_check() {
    sed "$3" "$tmp/$2" > "$tmp/mutant"
    if cmp -s "$tmp/mutant" "$tmp/$2"; then fail "$1 mutation"; fi
    build "$checked" "$tmp/mutant"
    status=0
    "$tmp/test" > "$tmp/error" 2>&1 || status=$?
    [ "$status" -eq 101 ] || fail "$1 expected trap"
}
trap_check snapshot direct 's/old(p).payload.data\[1\]/old(p).payload.data[0]/'
trap_check field direct 's/old(p).payload.tag + 1/old(p).payload.tag + 2/'
trap_check bounds direct 's/p.payload.data\[0\] = p/p.payload.data[2] = p/'
trap_check qualified chacha20poly1305 's/example geometry() ==/example geometry() !=/'
trap_check output blake2 's/result.bytes == 0/result.bytes == 1/'
trap_check range ghash-vectors 's/result == (start <= end/result != (start <= end/'

reject() {
    for tool in "$compiler" "$checked"; do
        status=0
        printf '%s\n' "$2" | "$tool" > "$tmp/bad.c" 2>"$tmp/error" || status=$?
        [ "$status" -eq 1 ] || fail "$1 expected rejection"
    done
}
base='#[derive(Copy)] struct A { b:B } #[derive(Copy)] struct B { x:[u32;2] }'
init='let mut a = A { b:B { x:[1,2] } };'
reject recursive 'struct T { x:T } fn main() {}'
reject cycle 'struct A{b:B} struct B{a:A} fn main() {}'
# Non-Copy children now support the same bounded depth as job records.
cat > "$tmp/deep" <<'MK'
struct A{b:B} struct B{c:C} struct C{x:u8}
fn observe(a: &A) -> u8 { a.b.c.x }
fn main() {
    let a = A { b: B { c: C { x: 23 } } };
    assert observe(&a) == 23;
}
MK
for tool in "$compiler" "$checked"; do
    "$tool" < "$tmp/deep" > "$tmp/deep.c" || fail 'owned depth'
    cc -std=c11 -Werror=return-type "$tmp/deep.c" -o "$tmp/owned"
    "$tmp/owned" || fail 'owned observation'
done
reject deep 'struct A{b:B} struct B{c:C} struct C{d:D} struct D{e:E} struct E{f:F} struct F{g:G} struct G{h:H} struct H{i:I} struct I{x:u8} fn main() {}'
reject deep-move 'struct A{b:B} struct B{c:C} struct C{x:u8} fn extract(a:&A)->C { a.b.c } fn main() {}'
reject inner-copy '#[derive(Copy)] struct A{b:B} struct B{x:u8} fn main() {}'
reject borrowed-field 'struct A{b:&B} struct B{x:u8} fn main() {}'
reject move 'struct A{b:B} struct B{x:u8} fn f(a:&A) -> B { a.b } fn main() {}'
reject omitted "$base fn main() { let a = A { b:B{} }; }"
reject duplicate "$base fn main() { let a = A { b:B{x:[1,2]}, b:B{x:[3,4]} }; }"
reject wrong-width "$base fn main() { let a = A { b:B{x:[1]} }; }"
reject wrong-element "$base fn main() { $init a.b.x[1] = 1u8; }"
reject missing "$base fn main() { $init a.b.y = 0; }"
reject immutable "$base fn f(a:&A) { a.b.x[0] += 1; } fn main() {}"
reject strengthen "$base fn g(b:&mut B) {} fn f(a:&A) { g(&mut a.b); } fn main() {}"
reject alias "$base fn f(a:&mut A,b:&B) {} fn main() { $init f(&mut a,&a.b); }"
reject alias-borrow "$base fn f(b:&mut B,x:&[u32]) {} fn main() { $init f(&mut a.b,&a.b.x); }"
reject width "$base fn f(x:&[u32;1]) {} fn main() { $init f(&a.b.x); }"
reject private-record 'mod a; fn f(x:&a::T) {} fn main() {} #file a struct T{x:u8}'
reject private-field 'mod a; fn f(x:&a::T) -> u8 { x.i.v } fn main() {} #file a pub struct T{pub i:I} pub struct I{v:u8}'
reject private-root 'mod a; fn f(x:&a::T) -> u8 { x.i.v } fn main() {} #file a pub struct T{i:I} pub struct I{pub v:u8}'
reject private-call 'mod a; fn f() {} fn main() { a::f(); } #file a fn f() {}'
reject path 'mod a; fn main() { let x = other::T { v:1 }; } #file a pub struct T{pub v:u8}'
reject absent 'mod a; fn f() {} fn main() { a::f(); } #file a pub fn g() {}'
reject invalid 'struct A { x:u8 } fn main() { let a = A::Bogus { x:1 }; }'
reject nominal 'mod a; mod b; fn main() { let x = a::T {v:1}; b::get(&x); } #file a pub struct T{pub v:u8} #file b pub struct T{pub v:u8} pub fn get(x:&T) {}'
echo 'Nested records passed for three packages with 19 tests including dependencies, 14 examples, 384 batch cases, streaming comparisons, 6 runtime faults and 25 refusals'
