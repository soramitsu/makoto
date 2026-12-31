#!/bin/sh
set -eu
compiler=$1
package=$2
checked=$3
catalog=$4
export LC_ALL=C
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-patterns.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Scalar match regression failed (%s)\n' "$1" >&2; exit 1; }
build() {
    "$1" < "$2" > "$tmp/test.c" || fail "$2"
    shift 2
    cc -std=c11 -O1 -Werror=return-type "$@" "$tmp/test.c" -o "$tmp/test"
}
stream() {
    "$package" lock "$catalog/$1" > "$tmp/lock"
    "$package" locked "$catalog/$1" "$tmp/lock" > "$tmp/library"
}
cat > "$tmp/match" <<'MK'
enum Action { On, Off }
fn action(tag: u64) -> Option<Action> {
    match tag {
        0 => Some(Action::On),
        1 => Some(Action::Off),
        _ => None,
    }
}
fn choice(b: bool) -> u8
    ensures match result { 1 => b, 2 => !b, _ => false }
{
    return match b { true => 1, false => 2 };
}
fn minimum(v: i64) -> u8 {
    match v {
        -9223372036854775808i64 => 1,
        -2 => 2,
        2 => 3,
        9223372036854775807 => 4,
        _ => 5,
    }
}
fn signed(v: i32) -> u8 {
    return match v { -2147483648i32 => 1, 2147483647 => 2, _ => 3 };
}
fn wide(v: u128) -> u8 {
    match v {
        7 => 1,
        18446744073709551623u128 => 2,
        340282366920938463463374607431768211455 => 3,
        _ => 4,
    }
}
fn narrow(v:u16) -> Option<u16> {
    Some(match v { 65535u16 => 0, 0 => 65535, _ => v })
}
fn sibling(v: usize) -> [u8; 2] {
    let a = match v { 0 => [1u8,2], 1 => [2u8,3], _ => [4u8; 2] };
    a
}
fn load(v: &mut u32) -> u32 { v += 1; v }
fn check(x: bool) -> u16 {
    let value: u16 = match x { true => 15, _ => 16 };
    value
}
fn main() {
    assert action(1) != None && action(2) == None;
    assert choice(true) == 1 && choice(false) == 2;
    assert minimum(i64::MIN) == 1 && minimum(-2) == 2 && minimum(2) == 3 && minimum(i64::MAX) == 4;
    assert signed(i32::MIN) == 1 && signed(i32::MAX) == 2 && signed(5) == 3;
    assert wide(7) == 1 && wide(18446744073709551623) == 2 && wide(u128::MAX) == 3 && wide(0) == 4;
    assert narrow(0) == Some(65535) && narrow(65535) == Some(0) && narrow(5) == Some(5);
    assert sibling(0) == [1u8,2] && sibling(1) == [2u8,3] && sibling(2) == [4u8;2];
    assert check(true) == 15 && check(false) == 16;
    let mut n = 0u32;
    let mut out = 0u8;
    match load(&mut n) {
        1 => { out = 1; }
        2 => { out = 2; },
        _ => { unreachable; }
    }
    assert out == 1 && n == 1;
}
MK
cat > "$tmp/expression" <<'MK'
fn complement(b: bool) -> Option<bool> { Some(match b { true => false, false => true }) }
fn choose(x: i64) -> Option<u8> { Some(match x { -8 => 1, 2 => 3, _ => 5 }) }
fn big(x: u128) -> Option<u64> { Some(match x { 7u128 => 1, 18446744073709551623 => 2, _ => 5 }) }
fn cut(x: bool) -> u8 requires match x { true => true, false => false } { 3 }
fn sample(b: bool) -> [u16; 2] {
    let cells: [u16; 2] = match b { true => [1,65535], false => [8;2] };
    cells
}
fn main() {
    assert complement(true) == Some(false) && complement(false) == Some(true);
    assert choose(-8) == Some(1) && choose(2) == Some(3) && choose(7) == Some(5);
    assert big(7) == Some(1) && big(18446744073709551623) == Some(2) && big(9) == Some(5);
    assert cut(true) == 3;
    assert sample(true) == [1u16, 65535] && sample(false) == [8u16;2];
}
MK
cat > "$tmp/assign" <<'MK'
fn choose(v: bool) -> u8 {
    let mut a: u8 = 1;
    a = match v { true => {a + 1} false => {a + 2} };
    a * 2
}
fn nested(v: u8, w: bool) -> u8 {
    let mut a = [0u8; 3];
    a[1] = match v { 0 => { 1 } 1 => { match w { true => 2, _ => 3 } } _ => 4 };
    a[1]
}
fn effect(out:&mut u8) { out += 1; }
fn main() {
    assert choose(true) == 4 && choose(false) == 6;
    assert nested(0, true) == 1 && nested(1, true) == 2 && nested(1, false) == 3 && nested(2, true) == 4;
    let mut x = 0u8;
    match true { false => {}, true => effect(&mut x) }
    assert x == 1;
}
MK
cat > "$tmp/contracts" <<'MK'
fn down(n: usize) -> usize
    requires match n { 7 => false, _ => true }
    ensures match result { 0 => true, _ => false }
    decreases n
{
    if n == 0 { 0 } else { down(n - 1) }
}
fn main() {
    assert down(3) == 0;
}
MK
cat > "$tmp/braced" <<'MK'
fn pick(x: i64) -> Option<u8> {
    Some(match x {
        -1 => { 3 }
        1 => { 5 },
        _ => { 7 },
    })
}
fn main() {
    assert pick(-1) == Some(3) && pick(1) == Some(5) && pick(2) == Some(7);
}
MK
arms() {
awk -v count="$1" -v extra="$2" 'BEGIN {
    print "fn all(n: u8) -> u8 { match n {"
    for (i=0; i<count; ++i) printf "0x%xu8 => %d,\n", i, 255-i
    if (extra) print "_ => 9,"
    print "} }"
    print "fn main() { assert all(255) == 0 && all(0) == 255 && all(113) == 142; }"
}'
}
arms 256 0 > "$tmp/all"
arms 256 1 > "$tmp/extra"
arms 255 0 > "$tmp/gap"
sed 's/down(3)/down(7)/' "$tmp/contracts" > "$tmp/pre"
sed 's/down(n - 1)/down(n)/' "$tmp/contracts" > "$tmp/decreases"
sed 's/0 => true/0 => false/' "$tmp/contracts" > "$tmp/post"
trap_test() {
    build "$1" "$tmp/$2"
    code=0
    "$tmp/test" </dev/null > /dev/null 2>&1 || code=$?
    [ "$code" -eq 101 ] || fail "$2 did not trap"
}
trap_test "$checked" post
refusals=0
for tool in "$compiler" "$checked"; do
    for file in match expression assign contracts braced all; do
        build "$tool" "$tmp/$file"
        "$tmp/test" </dev/null || fail "$file"
    done
    trap_test "$tool" pre
    trap_test "$tool" decreases
    for file in gap extra; do
        code=0
        "$tool" < "$tmp/$file" > "$tmp/bad.c" 2> "$tmp/err" || code=$?
        [ "$code" -eq 1 ] || fail "accepted $file"
        refusals=$((refusals+1))
    done
    while IFS= read -r text; do
        code=0
        printf '%s\n' "$text" | "$tool" > "$tmp/bad.c" 2> "$tmp/err" || code=$?
        [ "$code" -eq 1 ] || fail "accepted $text"
        refusals=$((refusals+1))
    done <<'MK'
fn f(x:bool)->u8{match x{true=>1}} fn main(){}
fn f(x:bool)->u8{match x{true=>1,true=>0}} fn main(){}
fn f(x:bool)->u8{match x{true=>1,false=>0,_=>2}} fn main(){}
fn f(x:bool)->u8{match x{1=>1,_=>0}} fn main(){}
fn f(x:bool)->u8{match x{true=>1,false=>false}} fn main(){}
fn f(x:u8)->u8{match x{false=>1,_=>0}} fn main(){}
fn f(x:u8)->u8{match x{0=>1}} fn main(){}
fn f(x:u8)->u8{match x{_=>1,0=>0}} fn main(){}
fn f(x:u8)->u8{match x{_=>1,_=>0}} fn main(){}
fn f(x:u8)->u8{match x{1=>1,0x01=>2,_=>0}} fn main(){}
fn f(x:u8)->u8{match x{1=>{1}0x01=>2,_=>0}} fn main(){}
fn f(x:u8)->u8{match x{1=>1,0x01u8=>2,_=>0}} fn main(){}
fn f(x:u8)->u8{match x{256=>1,_=>0}} fn main(){}
fn f(x:u8)->u8{match x{-1=>1,_=>0}} fn main(){}
fn f(x:u8)->u8{match x{0u16=>1,_=>0}} fn main(){}
fn f(x:u8)->u8{match x{u8::MAX=>1,_=>0}} fn main(){}
fn f(x:u8)->u8{match x{0=>1 1=>2,_=>0}} fn main(){}
fn f(x:u8)->u8{match x{0=>return 1,_=>0}} fn main(){}
fn f(x:u8)->u8{match x{0=>1,_=>{}}} fn main(){}
fn f(x:u16)->u8{match x{65536=>1,_=>0}} fn main(){}
fn f(x:u32)->u8{match x{4294967296=>1,_=>0}} fn main(){}
fn f(x:u64)->u8{match x{18446744073709551616=>1,_=>0}} fn main(){}
fn f(x:u128)->u8{match x{340282366920938463463374607431768211456=>1,_=>0}} fn main(){}
fn f(x:u128)->u8{match x{7u64=>1,_=>0}} fn main(){}
fn f(x:u128)->u8{match x{0x1_0000_0000_0000_0001u128=>1,18446744073709551617=>3,_=>0}} fn main(){}
fn f(x:usize)->u8{match x{1u64=>1,_=>0}} fn main(){}
fn f(x:i32)->u8{match x{-0=>1,0=>2,_=>0}} fn main(){}
fn f(x:i32)->u8{match x{-2147483649=>1,_=>0}} fn main(){}
fn f(x:i32)->u8{match x{2147483648=>1,_=>0}} fn main(){}
fn f(x:i64)->u8{match x{9223372036854775808=>1,_=>0}} fn main(){}
fn f(x:i64)->u8{match x{-9223372036854775809=>1,_=>0}} fn main(){}
fn f(x:i64)->u8{match x{-2i32=>1,_=>0}} fn main(){}
fn f(x:i64)->u8{match x{-1=>1,-0x1i64=>2,_=>0}} fn main(){}
fn f(x:bool)->Option<u8>{Some(match x{true=>1})} fn main(){}
fn f(x:bool)->Option<u8>{Some(match x{true=>1,false=>0,_=>2})} fn main(){}
fn f(x:i64)->Option<u8>{Some(match x{-2=>1,-2=>0,_=>2})} fn main(){}
fn f(x:i64)->Option<u8>{Some(match x{-2=>1,178=>0})} fn main(){}
fn f(x:u8)->Option<u8>{Some(match x{1=>{3}1=>0,_=>2})} fn main(){}
fn f(x:u16)->Option<u8>{Some(match x{65536=>1,_=>2})} fn main(){}
fn f(x:u128)->Option<u8>{Some(match x{1=>1,1u128=>0,_=>2})} fn main(){}
fn f(x:bool)->u8 requires match result{1=>true,_=>false} {1} fn main(){}
fn f(x:bool)->u8 requires match x{true=>true,false=>result==1} {1} fn main(){}
fn f(x:bool)->u8 requires match x{true=>true,false=>old(x)} {1} fn main(){}
fn f(x:bool)->u8 requires match x{true=>true} {1} fn main(){}
fn f(x:bool)->u8 requires match x{true=>1,false=>true} {1} fn main(){}
fn f(x:bool)->u8 requires match x{true=>true,true=>false} {1} fn main(){}
fn main(){let mut a:u8=0; match true{true=>a=1,false=>a=0}}
fn main(){let a:u8=0; a=match true{true=>{1}false=>{0}};}
fn main(){let mut a:u8=0; a=match true{true=>{1}false=>{false}};}
fn main(){let a:[u8;2]=match true{true=>[1;2],false=>[0;1]};}
fn main(){let a=match 2u8{2=>[1u16;2],_=>[1u32;2]};}
fn main(){let a=match 2u8{2=>[1u16;2],_=>[1u16;3]};}
MK
done
printf 'Scalar matching passed both modes, all 256 byte cases, %s refusals and 5 traps\n' "$refusals"

# The complete Kaigi closure includes generated Vesta and all Pasta tests.
stream kaigi_zk
[ "$(grep -c '^#\[test\]' "$tmp/library")" -eq 14 ] || fail "Kaigi source tests"
for tool in "$compiler" "$checked"; do
    build "$tool" "$tmp/library" -DMAKOTO_TEST
    [ "$(grep -c '^f_[0-9][0-9]*_.*();$' "$tmp/test.c")" -eq 14 ] || fail "Kaigi test runner"
    "$tmp/test" </dev/null || fail "Kaigi tests"
done
echo 'Kaigi and its dependencies passed all 14 original tests in both modes'

# SoraNet parameter selection uses a numeric match yielding optional records.
stream soranet_pq
[ "$(grep -c '^#\[test\]' "$tmp/library")" -eq 6 ] || fail "SoraNet source tests"
for tool in "$compiler" "$checked"; do
    build "$tool" "$tmp/library" -DMAKOTO_TEST
    [ "$(grep -c '^f_[0-9][0-9]*_.*();$' "$tmp/test.c")" -eq 6 ] || fail "SoraNet test runner"
    "$tmp/test" </dev/null || fail "SoraNet tests"
done
echo 'SoraNet PQ, sha3 and keccak passed all 6 original tests in both modes'
