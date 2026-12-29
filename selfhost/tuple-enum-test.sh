#!/bin/sh
# Qualified scalar constructors and match arms share the same packed
# layout. Include an exact 128-bit boundary and a signed high bit.
set -eu
seed=${1:?supply a Makoto seed executable}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-tuple-enum.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$tmp/main" <<'MKT'
#[derive(Copy)]
enum Mark { Pair(u8,u16), Exact(i64,u32,u16,u8), Bits(bool,i32,bool,u8), Single(usize), Empty }
#[derive(Copy)] enum H { X(usize,u8) }
fn left(a: u8, b: u16) -> Mark {
    return Mark::Pair(a, b);
}
fn number(x: Mark) -> u16 {
    match x {
        Mark::Pair(_, high) => high,
        _ => 0,
    }
}
fn main() {
    let sized = H::X(usize::MAX, 201);
    assert sized == H::X(usize::MAX, 201) && sized != H::X(0, 201);
    let pair = left(1, 62444);
    assert pair == Mark::Pair(1, 62444);
    assert pair != Mark::Pair(2, 62444);
    assert pair != Mark::Pair(1, 62445);
    assert pair != Mark::Single(1);
    assert number(pair) == 62444;
    assert number(Mark::Empty) == 0;
    let bits = Mark::Bits(false, -42, true, 200);
    match bits {
        Mark::Bits(flag, signed, other, tail) => {
            assert !flag && signed == -42 && other && tail == 200;
        },
        _ => { assert false; }
    }
    let full = Mark::Exact(i64::MIN, u32::MAX, u16::MAX, u8::MAX);
    match full {
        Mark::Exact(a, b, c, d) => {
            assert a == i64::MIN;
            assert b == u32::MAX && c == u16::MAX && d == u8::MAX;
        },
        _ => { assert false; }
    }
}
MKT
"$seed" < "$tmp/main" > "$tmp/test.c"
"${CC:-cc}" -std=c11 -O1 -Werror=return-type -Werror=incompatible-pointer-types "$tmp/test.c" -o "$tmp/test"
"$tmp/test"
rejected=0
while IFS= read -r line; do
    printf '%s\n' '#[derive(Copy)] enum E { X(u8,u16), Y }' "$line" > "$tmp/bad"
    if "$seed" < "$tmp/bad" > "$tmp/bad.c" 2> "$tmp/reason"; then
        echo "Unexpected acceptance of $line" >&2
        exit 1
    fi
    rejected=$((rejected + 1))
done <<'BAD'
#[derive(Copy)] enum Wide { X(u64, u64) } fn main(){}
#[derive(Copy)] enum Spare { X(u64, u32, u16, u8, bool) } fn main(){}
#[derive(Copy)] enum Bad { X(u8, Unknown) } fn main(){}
#[derive(Copy)] enum Bad { X(u8,) } fn main(){}
fn main(){let p = E::X;}
fn main(){let p = E::X(1);}
fn main(){let p = E::X(1,2,3);}
fn main(){let p = E::X(false,2);}
fn main(){let p = E::X(1,65536);}
fn main(){let p = E::X(256,0);}
fn main(){let p = E::X(1u16,2u8);}
fn main(){match E::X(1,2){E::X(a)=>{},_=>{}}}
fn main(){match E::X(1,2){E::X(a,a)=>{},_=>{}}}
fn main(){match E::X(1,2){E::X(_,_,_)=>{},_=>{}}}
fn main(){match E::X(1,2){E::X(_,b)=>{},_=>{assert b==2;}}}
fn main(){let a=0u8;match E::X(1,2){E::X(a,b)=>{},_=>{}}}
fn main(){match E::X(1,2){E::X(a,b)=>{let x:u8=b;},_=>{}}}
fn main(){match E::X(1,2){E::X(_,b)=>{b=2;},_=>{}}}
BAD
echo "Checked mixed-width enum fields, signed values and the exact size boundary. Refused $rejected invalid programs."
