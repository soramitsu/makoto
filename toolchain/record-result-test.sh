#!/bin/sh
set -eu
compiler=$1
package=$2
checked=$3
catalog=$4
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-record-result.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Result record regression failed (%s)\n' "$1" >&2; exit 1; }
build() {
    "$tool" < "$1" > "$tmp/test.c" || fail "$1"
    shift
    cc -std=c11 -Werror=return-type -O1 "$@" "$tmp/test.c" -o "$tmp/test"
}
exercise() {
    for tool in "$compiler" "$checked"; do
        build "$1"
        "$tmp/test" || fail "$1"
    done
}
fault() {
    source=$1
    change=$2
    shift 2
    tool=$checked
    sed "$change" "$source" > "$tmp/mutant"
    if cmp -s "$tmp/mutant" "$source"; then fail "$change absent"; fi
    build "$tmp/mutant" "$@"
    code=0
    "$tmp/test" > "$tmp/out" 2> "$tmp/error" || code=$?
    [ "$code" -eq 101 ] || fail "$change missed"
}
"$package" lock "$catalog/uuid" > "$tmp/pin"
"$package" locked "$catalog/uuid" "$tmp/pin" > "$tmp/uuid"
[ "$(grep -c '^example ' "$tmp/uuid")" = 40 ] || fail 'UUID example inventory'
tool=$checked
build "$tmp/uuid" -DMAKOTO_TEST
[ "$(grep -c 'm_bool admitted=' "$tmp/test.c")" = 40 ] || fail 'generated examples'
"$tmp/test"
# A proposed outcome must have the correct constructor, variant,
# record bytes and post-state, regardless of initial parameter order.
fault "$tmp/uuid" 's/== Err(ParseError::Invalid);/!= Err(ParseError::Invalid);/' -DMAKOTO_TEST
fault "$tmp/uuid" 's/== Variant::RFC4122;/== Variant::Microsoft;/' -DMAKOTO_TEST
fault "$tmp/uuid" 's/103, 229, 80, 68/104, 229, 80, 68/' -DMAKOTO_TEST

# Keep every library, specification and lemma byte. Only the empty
# test runner is replaced to exercise the public API directly.
cat > "$tmp/use" <<'MKT'
mod uuid;
use uuid::Uuid;
use uuid::ParseError;
use uuid::parse_str;
use uuid::parse_canonical;
fn first_digit(s: &[u8]) -> Result<u8, ParseError> {
    let id = parse_str(&s)?;
    Ok(id.bytes[0])
}
fn factored(s: &[u8]) -> Result<Uuid, ParseError> {
    let first = first_digit(&s)?;
    let id = parse_canonical(&s)?;
    assert id.bytes[0] == first;
    Ok(id)
}
fn main() {
    let lower = b"67e55044-10b1-426f-9247-bb680e5fe0c8";
    let expected = Uuid { bytes: [103,229,80,68,16,177,66,111,146,71,187,104,14,95,224,200] };
    let canonical = factored(&lower);
    assert is_ok(canonical);
    assert canonical == Ok(expected);
    let simple = b"67E5504410B1426F9247BB680E5FE0C8";
    let parsed = parse_str(&simple);
    assert parsed == canonical;
    let strict = factored(&simple);
    assert is_err(strict);
    assert strict == Err(ParseError::Invalid);
    let invalid = b"67z55044-10b1-426f-9247-bb680e5fe0c8";
    let bad = factored(&invalid);
    assert bad == strict;
    let pair = uuid::as_u64_pair(&expected);
    let rebuilt = uuid::from_u64_pair(pair.hi, pair.lo);
    assert rebuilt == expected;
    let mut out = [0u8; 36];
    let wrote = uuid::format_hyphenated(&rebuilt.bytes, &mut out);
    assert wrote && out == lower;
    let mut data = [0u8; 16];
    let mut i: usize = 0;
    while i < 256 decreases 256 - i {
        data[0] = i as u8;
        let id = uuid::from_random_bytes(data);
        let success = uuid::format_hyphenated(&id.bytes, &mut out);
        assert success;
        let back = factored(&out);
        assert back == Ok(id);
        i += 1;
    }
}
MKT
sed -n '/^#file /,$p' "$tmp/uuid" >> "$tmp/use"
exercise "$tmp/use"
fault "$tmp/use" 's/is_ok(result) ==> accepted/is_err(result) ==> accepted/'
fault "$tmp/use" 's/return Ok(Uuid { bytes: b });/return Err(ParseError::Invalid);/'

# Exercise propagation in both directions across distinct representations.
cat > "$tmp/record" <<'MKT'
#[derive(Copy)]
struct Pair { first: u8, bytes: [u8; 2] }
#[derive(Copy)]
struct Counter { n: u64 }
fn pair(ok: bool) -> Result<Pair, i64>
    ensures is_ok(result) == ok && is_err(result) == !ok
    ensures match result {
        Err(code) => code == -41i64,
        Ok(p) => p.first == 13 && (forall |i in 0..2| p.bytes[i] == 24),
    }
{
    if !ok { return Err(-41i64); }
    Ok(Pair { bytes: [24, 24], first: 13 })
}
fn next_counter(ok: bool) -> Result<Counter, i64> {
    let p = pair(ok)?;
    Ok(Counter { n: p.first as u64 })
}
fn integer(ok: bool) -> Result<u64, i64> {
    let p = next_counter(ok)?;
    Ok(p.n)
}
fn scalar(ok: bool) -> Result<Counter, i64> {
    let n = integer(ok)?;
    Ok(Counter { n:n })
}
fn main() {
    let a = pair(false);
    let b = pair(true);
    assert a != b && a == Err(-41i64);
    assert is_err(a) && is_ok(b);
    assert b == Ok(Pair { bytes: [24,24], first: 13 });
    match a {
        Ok(_) => { assert false; }
        Err(code) => { assert code == -41i64; }
    }
    match b {
        Ok(value) => { assert value.bytes[0] == 24 && value.first == 13; }
        Err(_) => { assert false; }
    }
    let propagated = scalar(false);
    let converted = scalar(true);
    assert propagated == Err(-41i64);
    assert converted == Ok(Counter { n:13 });
}
MKT
exercise "$tmp/record"
fault "$tmp/record" 's/code == -41i64,/code == -40i64,/'
fault "$tmp/record" 's/p.bytes\[i\] == 24/p.bytes[i] == 23/'
fault "$tmp/record" 's/propagated == Err(-41i64)/propagated == Err(-1i64)/'

while read -r source; do
    for tool in "$compiler" "$checked"; do
        code=0
        printf '%s\n' "$source" | "$tool" > "$tmp/rejected.c" 2> "$tmp/error" || code=$?
        [ "$code" -eq 1 ] || fail "$source"
    done
done <<'BAD'
struct A{x:u8} fn f()->Result<A,u8> { Ok(A{x:1}) } fn main() {}
#[derive(Copy)] struct A{x:u8} fn f()->Result<&A,u8> { Err(1) } fn main() {}
#[derive(Copy)] struct A{x:u8} fn f()->Result<A,&u8> { Ok(A{x:1}) } fn main() {}
#[derive(Copy)] struct A{x:u8} #[derive(Copy)] struct B{x:u8} fn f()->Result<A,A> { Err(B{x:1}) } fn main() {}
#[derive(Copy)] struct A{x:u8} fn f()->Result<A,u8> { Ok(1u8) } fn main() {}
#[derive(Copy)] struct A{x:u8} fn f()->Result<A,u8> { Err(A{x:1}) } fn main() {}
#[derive(Copy)] struct A{x:u8} fn f()->Result<A,u8> { Err(256) } fn main() {}
#[derive(Copy)] struct A{x:u8} fn f()->Result<A,u8> { Ok(A{y:1}) } fn main() {}
#[derive(Copy)] struct A{x:u8} fn f()->Result<A,u8> { Ok(A{x:1,x:1}) } fn main() {}
#[derive(Copy)] struct A{x:u8} fn f()->Result<A,u8> { Some(A{x:1}) } fn main() {}
#[derive(Copy)] struct A{x:u8} #[derive(Copy)] struct B{x:u8} fn f()->Result<A,u8> { Ok(B{x:1}) } fn main() {}
#[derive(Copy)] struct A{x:u8} #[derive(Copy)] struct B{x:u8} fn f(x:Result<A,u8>,y:Result<B,u8>)->bool { x==y } fn main() {}
#[derive(Copy)] struct A{x:u8} fn f(x:Result<A,u8>,y:Result<A,u32>)->bool { x==y } fn main() {}
#[derive(Copy)] struct A{x:u8} fn f(x:Result<A,u8>) { x=Err(1); } fn main() {}
#[derive(Copy)] struct A{x:u8} fn f(x:Result<A,u8>)->u8 { match x { Ok(v)=>v.x, Err(e)=>v.x } } fn main() {}
#[derive(Copy)] struct A{x:u8} fn f(x:Result<A,u8>)->u8 { match x { Ok(v)=>v.x, Err(e)=>e.x } } fn main() {}
#[derive(Copy)] struct A{x:u8} fn f()->Result<A,u8> ensures match result { Ok(v)=>true, Err(e)=>e.x == 0 } { Err(1) } fn main() {}
#[derive(Copy)] struct A{x:u8} fn f()->Result<A,u8> { Err(1) } fn g()->Result<u8,u32> { let v=f()?; Ok(v.x) } fn main() {}
#[derive(Copy)] struct A{x:u8} fn f()->Result<A,u8> { Err(1) } fn g()->Option<u8> { let v=f()?; Some(v.x) } fn main() {}
fn f(x:Option<u8>) ensures is_ok(x) {} fn main() {}
fn f(x:u8) ensures is_err(x) {} fn main() {}
fn f(x:u8) { assert is_ok(x); } fn main() {}
mod a; fn f()->Result<a::A,u8> { Err(1) } fn main() {} #file a #[derive(Copy)] struct A{x:u8}
mod a; fn f()->Result<a::A,u8> { Ok(a::A{x:1}) } fn main() {} #file a #[derive(Copy)] pub struct A{x:u8}
BAD
echo 'UUID passed 40 examples and 256 round trips with Result propagation, 8 runtime failures and 24 compiler refusals'
