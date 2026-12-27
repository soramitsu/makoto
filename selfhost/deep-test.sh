#!/bin/sh
set -eu
compiler=$1
package=$2
checked=$3
catalog=$4
export LC_ALL=C
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-deep.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Deep record regression failed (%s)\n' "$1" >&2; exit 1; }
build() {
    "$1" < "$2" > "$tmp/test.c" || fail "$2"
    shift 2
    cc -std=c11 -O1 -Werror=return-type "$@" "$tmp/test.c" -o "$tmp/test"
}
stream() {
    "$package" lock "$catalog/$1" > "$tmp/lock"
    "$package" locked "$catalog/$1" "$tmp/lock" > "$tmp/library"
}
cat > "$tmp/deep" <<'MK'
type Row = [u64; 2];
#[derive(Copy)]
struct Leaf { cells: Row, tag: u32 }
#[derive(Copy)]
struct Branch { left: Leaf, right: Leaf }
#[derive(Copy)]
struct Root { head: Branch }
#[derive(Copy)]
struct Wrap { inner: Root }
fn select(x: bool) -> Option<Row> {
    if x { Some([1u64, 0x100000000]) } else { None }
}
fn read(a: &Wrap) -> u64 { a.inner.head.left.cells[1] }
fn bump(a: &mut Wrap)
    ensures a.inner.head.left.cells[1] == old(a).inner.head.left.cells[1] + 1
{ a.inner.head.left.cells[1] += 1; }
fn set(n: u64, v: u64) -> u64 { n + v }
fn main() {
    let x = match select(true) { Some(v) => v, None => [0u64;2] };
    let y = match select(false) { Some(v) => v, None => [2u64;2] };
    let leaf = Leaf { cells: x, tag: 3 };
    let mut outer = Wrap { inner: Root { head: Branch { left: leaf, right: Leaf { cells: y, tag: 4 } } } };
    let saved = outer;
    bump(&mut outer);
    assert read(&outer) == 0x100000001 && read(&saved) == 0x100000000;
    assert outer.inner.head.right.cells[0] == 2;
    outer.inner.head.left.tag = 11;
    assert outer.inner.head.left.tag == 11 && saved.inner.head.left.tag == 3;
    let b: Option<[u8;2]> = Some([1u8, 2]);
    let h: Option<[u16;2]> = Some([3u16, 1000]);
    let w: Option<[u32;2]> = Some([3u32, 1000000]);
    let hi: Option<[u64;2]> = Some([1u64, 0xff00000000]);
    assert b != None && h != None && w != None;
    assert hi != select(true);
    let h2 = match h { Some(v) => v, None => [0u16;2] };
    let w2 = match w { Some(v) => v, None => [0u32;2] };
    assert h2[1] == 1000 && w2[1] == 1000000;
    assert set(if true { 4 } else { 5 }, if false { 1 } else { 2 }) == 6;
}
MK
cat > "$tmp/tail" <<'MK'
type Row = [u64;2];
#[derive(Copy)]
struct Pair { x: Row }
fn select(v: bool) -> Option<Row> {
    return if v { Some([1u64,2]) } else { None };
}
fn wrap(v: bool) -> Option<Pair> {
    return match select(v) { Some(r) => Some(Pair { x: r }), None => None, };
}
fn choose(a: bool, b: bool) -> Option<Pair> {
    let dest = match select(a) {
        Some(row) => row,
        None => { match select(b) { Some(row) => row, None => { return None; } } }
    };
    let mut pair = match wrap(a) {
        Some(item) => item,
        None => { match wrap(b) { Some(item) => item, None => { return None; } } }
    };
    pair.x[0] += dest[1];
    return Some(pair);
}
fn main() {
    assert choose(false, false) == None;
    let a = match choose(false, true) { Some(item) => item, None => { unreachable; } };
    assert a.x[0] == 3 && a.x[1] == 2;
    assert choose(true, false) == choose(false, true);
}
MK
cat > "$tmp/branch" <<'MK'
type Data = [u8; 3];
fn copy(a: &[u8]) -> Data { [a[0],a[1],a[2]] }
fn bump(a: &mut Data) { a[0] += 1; }
fn choose(take: bool) -> Data {
    let a = if take {
        let mut local = [17u8,18,19];
        bump(&mut local);
        copy(&local)
    } else {
        copy(b"abc")
    };
    a
}
fn yes(a: [u16;2]) -> bool { a[1] == 258 }
fn main() {
    assert choose(true) == [18u8,18,19];
    assert choose(false) == [97u8,98,99];
    let mut h = [255u16, 258];
    let v: Option<[u16;2]> = Some(h);
    h[1] = 5;
    let ok = match v { Some(inner) => yes(inner), None => false };
    assert ok && h[1] == 5;
}
MK
cat > "$tmp/contract" <<'MK'
type Row = [u64; 2];
fn select(v:bool) -> Option<Row>
  ensures match result { Some(values) => values[1] == 0x100000000, None => !v, }
{ return if v { Some([1u64, 0x100000000]) } else { None }; }
fn main() { assert select(true) != None && select(false) == None; }
MK
cat > "$tmp/quant" <<'MK'
type Row = [u64; 2];
fn select(v:bool) -> Option<Row>
  ensures match result { Some(values) => forall |i in 0..2| values[i] >= 1, None => !v, }
{ return if v { Some([1u64, 0x100000000]) } else { None }; }
fn main() { assert select(true) != None && select(false) == None; }
MK
sed 's/values\[1\] == 0x100000000/values[1] == 0/' "$tmp/contract" > "$tmp/false"
sed 's/values\[1\] == 0x100000000/values[2] == 0/' "$tmp/contract" > "$tmp/bounds"
sed 's/i in 0\.\.2/i in 0..3/' "$tmp/quant" > "$tmp/domain"
sed 's/old(a)\.inner\.head\.left\.cells\[1\] + 1/old(a).inner.head.left.cells[1] + 2/' "$tmp/deep" > "$tmp/snapshot"
for test in false bounds domain snapshot; do
    build "$checked" "$tmp/$test"
    code=0
    "$tmp/test" </dev/null >/dev/null 2>&1 || code=$?
    [ "$code" -eq 101 ] || fail "$test did not trap"
done
# The parent may own a Copy child. A Copy parent cannot contain an
# owning child, including through a multi-level field path.
cat > "$tmp/owned" <<'MK'
#[derive(Copy)] struct A { x:u8 }
#[derive(Copy)] struct B { a:A }
struct C { b:B }
fn main() {
    let c = C { b:B { a:A { x:42 } } };
    assert c.b.a.x == 42;
}
MK
refusals=0
for tool in "$compiler" "$checked"; do
    build "$tool" "$tmp/owned"
    "$tmp/test"
    for file in deep tail branch contract quant; do
        build "$tool" "$tmp/$file"
        "$tmp/test" </dev/null || fail "$file"
    done
    while IFS= read -r text; do
        code=0
        printf '%s\n' "$text" | "$tool" >"$tmp/bad.c" 2>"$tmp/err" || code=$?
        [ "$code" -eq 1 ] || fail "accepted $text"
        refusals=$((refusals+1))
    done <<'MK'
type Row=[u64;2]; fn f()->Option<Row>{Some([1u64])} fn main(){}
type Row=[u64;2]; fn f()->Option<Row>{Some([1u32,2])} fn main(){}
type Row=[u64;2]; fn f()->Option<&Row>{None} fn main(){}
fn f()->Option<[u16;65536]>{None} fn main(){}
fn f()->Option<[u32;3u16]>{None} fn main(){}
fn f()->Option<[u64]>{None} fn main(){}
fn f()->Option<[i64;3]>{None} fn main(){}
fn f()->Option<[u16;2]>{Some([1u16;3])} fn main(){}
fn f()->Option<[u32;2]>{Some([1u64;2])} fn main(){}
fn f()->Option<[u64;3]>{Some([1u8;3])} fn main(){}
fn f()->Option<[u16;2]>{None} fn main(){let x:Option<[u32;2]> = f();}
fn f()->Option<[u16;2]>{None} fn main(){let x:Option<[u16;3]> = f();}
fn f()->Option<[u16;2]>{None} fn main(){let a = match f(){Some(v)=>v,None=>[0u16;3]};}
fn f()->Option<[u32;2]>{None} fn main(){let a = match f(){Some(v)=>v,None=>{[0u32;3]}};}
fn f()->Option<[u64;2]>{None} fn main(){let a = match f(){Some(v)=>v,None=>{match f(){Some(w)=>w,None=>[0u32;2]}}};}
fn f()->Option<[u64;2]>{None} fn main(){let a = match f(){Some(v)=>v,None=>{match f(){Some(w)=>w,None=>[0u64;3]}}};}
fn f()->Option<[u32;2]>{None} fn main(){match f(){Some(v)=>{v[0]=3;},None=>{}}}
fn f()->Option<[u32;2]>{None} fn main(){let a = match f(){Some(v)=>v,None=>v};}
fn f()->Option<[u32;2]>{None} fn main(){let a = match f(){Some(v)=>v,None=>[0u32;2]}; let b=v;}
fn f()->Option<u32>{None} fn main(){let a=match f(){Some(v)=>v,None=>{}};}
fn f()->u8{return if true {1} else {true};} fn main(){}
fn f()->u8{return if true {1};} fn main(){}
fn f()->u8{return if true {1} else {2}} fn main(){}
fn f(v:Option<u8>)->u8{return match v{Some(w)=>w,None=>false};} fn main(){}
fn f(v:Option<u8>)->u8{return match v{Some(w)=>w};} fn main(){}
fn f(v:Option<u8>)->u8{return match v{Some(w)=>w,None=>{}};} fn main(){}
fn f(v:Option<u8>)->u8{return match v{Some(w)=>w,None=>0}} fn main(){}
fn f(v:Option<u8>)->u8{return match v{Some(w)=>w,None=>0}; 1} fn main(){}
fn f(v:Option<u8>)->u8{return match v{Some(w)=>w,Some(k)=>k};} fn main(){}
fn f()->[u8;2]{[0;2]} fn main(){assert f() == [0u8;3];}
fn f()->[u8;2]{[0;2]} fn main(){assert f() == [0u16;2];}
fn main(){let a = if true {let x = [1u16;2]; x} else {[0u16;3]};}
fn main(){let a = if true {let x = [1u32;2]; x} else {[0u64;2]};}
fn main(){let a = if true {let x = [1u32;2]; x} else {x};}
#[derive(Copy)] struct A { a:A } fn main(){}
#[derive(Copy)] struct A { b:B } #[derive(Copy)] struct B { a:A } fn main(){}
#[derive(Copy)] struct A { x:u8 } #[derive(Copy)] struct B { a:A } #[derive(Copy)] struct C { b:B } fn bad(c:C)->u8 { c.b.z.x } fn main(){}
#[derive(Copy)] struct A { x:u8 } #[derive(Copy)] struct B { a:A } #[derive(Copy)] struct C { b:B } fn bad(c:C)->u8 { c.b.a.x.foo } fn main(){}
#[derive(Copy)] struct A { x:u8 } #[derive(Copy)] struct B { a:A } #[derive(Copy)] struct C { b:B } fn bad(c:&C) { c.b.a.x = 0; } fn main(){}
#[derive(Copy)] struct A { x:u8 } #[derive(Copy)] struct B { a:A } #[derive(Copy)] struct C { b:B } fn bad(c:&mut C) { c.b.a.x = true; } fn main(){}
struct A { x:u8 } #[derive(Copy)] struct B { a:A } #[derive(Copy)] struct C { b:B } fn main(){}
#[derive(Copy)] struct A { x:u8 } struct B { a:A } #[derive(Copy)] struct C { b:B } fn main(){}
#[derive(Copy)] struct A { x:[u64;40000] } #[derive(Copy)] struct B { a:A } #[derive(Copy)] struct C { x:B,y:B } fn main(){}
#[derive(Copy)] struct A { x:u8 } #[derive(Copy)] struct B { a:A } #[derive(Copy)] struct C { b:B } #[derive(Copy)] struct D { c:C } #[derive(Copy)] struct E { d:D } #[derive(Copy)] struct F { e:E } #[derive(Copy)] struct G { f:F } #[derive(Copy)] struct H { g:G } #[derive(Copy)] struct I { h:H } fn main(){}
fn f()->Option<[u64;2]> ensures match result { Some(v)=>v[1] == true, None=>true, } {None} fn main(){}
fn f()->Option<[u32;2]> ensures match result { Some(v)=>v[1] == 0, None=>v[0] == 0, } {None} fn main(){}
fn f()->Option<[u32;2]> ensures match result { Some(v)=>v[1] == 0, None=>forall |k in 0..2| v[k] == 0, } {None} fn main(){}
MK
done
printf 'Deep records and array payloads passed in both modes with %d refusals and 4 checked traps\n' "$refusals"
# Public interoperability vectors from the libraries' conformance fixtures.
hex() {
    awk -v numbers="$1" '{
        for(i=1;i<=length($0);i+=2) {
            a=index("0123456789abcdef",substr($0,i,1))
            b=index("0123456789abcdef",substr($0,i+1,1))
            if(a==0 || b==0) exit 1
            n=16*(a-1)+b-1
            if(numbers) printf "%d ",n
            else printf "%c",n
        }
    }'
}
# RFC 8032 section 7.1 test 1. The driver takes the digest as its last field.
hex 0 > "$tmp/curve25519_dalek.in" <<'END'
01
d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a
e5564300c360ac729086e2cc806e828a84877f1eb8e5d974d873e06522490155
5fb8821590a33bacc61e39701cf9b46bd25bf5f0595bbe24655141438e7a100b
2771062b6b536fe7ffbdda0320c3827b035df10d284df3f08222f04dbca7a4c20ef15bdc988a22c7207411377c33f2ac09b1e86a046234283768ee7ba03c0e9f
END
printf '11\n' > "$tmp/curve25519_dalek.expected"
# RFC 7748 section 6.1. Alice's test scalar and Bob's public key.
hex 0 > "$tmp/x25519_dalek.in" <<'END'
77076d0a7318a57d3c16c17251b26645df4c2f87ebc0992ab177fba51db92c2a
de9edb7d7b7dc1b4d35b61c2ece435373f8343c85b78674dadfc7e146f882b4f
END
hex 1 > "$tmp/x25519_dalek.expected" <<'END'
8520f0098930a754748b7ddcb43ef75a0dbf3a0d26381af4eba4a98eaa9b4e6a
4a5d9d5ba4ce2de1728e3bf480350f25e07e21c947d19e3376f09b3c1e161742
END
printf '1\n' >> "$tmp/x25519_dalek.expected"
for name in curve25519_dalek x25519_dalek; do
    stream "$name/conformance"
    for tool in "$compiler" "$checked"; do
        build "$tool" "$tmp/library"
        "$tmp/test" < "$tmp/$name.in" > "$tmp/out" || fail "$name conformance"
        cmp "$tmp/out" "$tmp/$name.expected"
    done
done
echo 'Both RFC vectors passed both modes'
# Run all original tests in both closures with their unchanged companions.
for name in blst iroha_pasta; do
    case $name in
        blst) count=13; examples=20 ;;
        iroha_pasta) count=12; examples=0 ;;
    esac
    stream "$name"
    [ "$(grep -c '^#\[test\]' "$tmp/library")" -eq "$count" ] || fail "$name tests"
    for tool in "$compiler" "$checked"; do
        build "$tool" "$tmp/library" -DMAKOTO_TEST
        [ "$(grep -c '^f_[0-9][0-9]*_.*();$' "$tmp/test.c")" -eq "$count" ] || fail "$name runner"
        if [ "$tool" = "$checked" ]; then
            [ "$(grep -c '^m_bool admitted=1;' "$tmp/test.c" || :)" -eq "$examples" ] || fail "$name examples"
        fi
        "$tmp/test" </dev/null || fail "$name"
    done
    printf '%s passed in both modes with %d tests and %d checked examples\n' "$name" "$count" "$examples"
done
