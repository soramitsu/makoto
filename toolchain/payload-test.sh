#!/bin/sh
set -eu
compiler=$1
checked=$2
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-payload.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Scalar enum regression failed (%s)\n' "$1" >&2; exit 1; }
build() {
    "$1" < "$2" > "$tmp/test.c" || fail "$2"
    cc -std=c11 -O1 -Werror=return-type "$tmp/test.c" -o "$tmp/test"
}
cat > "$tmp/source" <<'MKT'
#[derive(Copy)] enum Code { Empty, Byte(u8), Half(u16), Word(u32), Wide(u64), At(usize), Delta(i64), Signed(i32), Flag(bool) }
#[derive(Copy)] enum Other { Byte(u8) }
fn report(ok:bool)->Result<usize,Code>
    ensures is_ok(result) == ok
    ensures !ok ==> err_spec(result) == Code::At(usize::MAX)
{
    if ok { return Ok(7); }
    Err(Code::At(usize::MAX))
}
fn next(ok:bool)->Result<usize,Code> {
    let item=report(ok)?;
    Ok(item+1)
}
fn byte(a:Code)->u8 {
    match a {
        Code::Byte(x) => x,
        Code::Flag(_) => 1,
        Code::Empty => 0,
        _ => 2,
    }
}
fn unwrap(n:Option<Code>)->u8 {
    match n {
        Some(item) => byte(item),
        None => 0,
    }
}
fn main() {
    let enabled=Code::Flag(true);
    assert enabled != Code::Flag(false) && enabled != Code::Empty;
    let bit=byte(enabled);
    assert bit == 1 && byte(Code::Empty)==0;
    let sample=Code::Byte(255);
    let opt:Option<Code> = Some(sample);
    assert unwrap(opt)==255 && sample==Code::Byte(255);
    let first=Code::Half(65535);
    let k:u16=match first { Code::Half(v)=>v, _=>0 };
    assert k==65535;
    let word:u32=match Code::Word(u32::MAX) { Code::Word(w)=>w, _=>0 };
    assert word==u32::MAX;
    let wide=Code::Wide(u64::MAX);
    assert wide!=Code::At(usize::MAX);
    let high:u64=match wide { Code::Wide(y)=>y, _=>0 };
    assert high==u64::MAX;
    let signed:i32=match Code::Signed(i32::MIN) { Code::Signed(s)=>s, _=>0 };
    assert signed==i32::MIN;
    let n:i64=match Code::Delta(i64::MIN) { Code::Delta(i)=>i, _=>0 };
    assert n==i64::MIN;
    match enabled { Code::Flag(flag)=>{assert flag;}, _=>{assert false;} }
    let problem=next(false);
    assert problem==Err(Code::At(usize::MAX));
    assert problem!=Err(Code::At(0));
    let good=next(true);
    assert good==Ok(8);
}
MKT
for tool in "$compiler" "$checked"; do
    build "$tool" "$tmp/source"
    "$tmp/test" || fail 'payload round trips'
done
sed 's/ensures !ok ==> err_spec(result) == Code::At(usize::MAX)/ensures !ok ==> err_spec(result) == Code::At(0)/' "$tmp/source" > "$tmp/false"
build "$checked" "$tmp/false"
code=0
"$tmp/test" >/dev/null 2>&1 || code=$?
[ "$code" -eq 101 ] || fail 'wrong error position'
decl='#[derive(Copy)] enum E { X(u8), B(bool), Z } #[derive(Copy)] enum F { X(u8), B(bool), Z }'
refused=0
while read -r bad; do
    for tool in "$compiler" "$checked"; do
        code=0
        printf '%s %s\n' "$decl" "$bad" | "$tool" > "$tmp/test.c" 2> "$tmp/err" || code=$?
        [ "$code" -eq 1 ] || fail "$bad"
    done
    refused=$((refused+1))
done <<'BAD'
enum H { X(u8) } fn main(){}
#[derive(Copy)] enum H { X(u128) } fn main(){}
#[derive(Copy)] enum H { X(i128) } fn main(){}
#[derive(Copy)] enum H { X(usize,u64) } fn main(){}
#[derive(Copy)] enum H { X(u8), X(bool) } fn main(){}
#[derive(Copy)] enum H { X() } fn main(){}
#[derive(Copy)] enum H { X(Vec<u8>) } fn main(){}
#[derive(Copy)] enum H { X(&[u8]) } fn main(){}
#[derive(Copy)] enum H { X(H) } fn main(){}
#[derive(Copy)] enum H { X(E) } fn main(){}
const V:E=E::X; fn main(){}
fn main(){let q=E::X;}
fn main(){let q=E::X();}
fn main(){let q=E::X(1,2);}
fn main(){let q=E::X(false);}
fn main(){let q=E::X(256);}
fn main(){let q=E::X(1u32);}
fn main(){let q=E::Z(0);}
fn main(){let q=E::B(0);}
fn main(){let q:E=F::X(1);}
fn main(){assert E::X(1)==F::X(1);}
fn main(){assert E::X(1)<E::X(2);}
fn main(){let x=E::X(3) as u8;}
fn main(){let a:Option<E> = Some(F::X(1));}
fn bad()->Result<u8,E>{Err(F::X(1))} fn main(){}
fn main(){match E::X(1){E::X=>{},_=>{}}}
fn main(){match E::X(1){E::X(x,y)=>{},_=>{}}}
fn main(){match E::X(1){E::X(x)=>{},E::X(y)=>{},_=>{}}}
fn main(){match E::X(1){E::Z(z)=>{},_=>{}}}
fn main(){match E::X(1){F::X(x)=>{},_=>{}}}
fn main(){match E::X(1){E::X(x)=>{},E::Z=>{}}}
fn main(){match E::X(1){E::X(x)=>{x=1;},_=>{}}}
fn main(){match E::X(1){E::X(x)=>{},_=>{assert x==1;}}}
fn main(){let x=1u8;match E::X(1){E::X(x)=>{},_=>{}}}
fn main(){let a:u8=match E::X(1){E::X=>1,_=>2};}
fn main(){let a:u8=match E::X(1){E::X(x)=>x,E::B(b)=>b,E::Z=>0};}
fn main(){let a:u8=match E::X(1){E::X(x)=>x,E::X(_)=>2,_=>3};}
fn main(){let a:u8=match E::X(1){E::X(x)=>x,_=>x};}
BAD
printf 'Scalar enum variants passed all eight supported payload types, a wrong error value trapped and %s invalid programs were refused.\n' "$refused"
