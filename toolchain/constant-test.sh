#!/bin/sh
set -eu
compiler=$1
package=$2
checked=$3
catalog=$4
export LC_ALL=C
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-constants.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Constant regression failed (%s)\n' "$1" >&2; exit 1; }
build() {
    "$1" < "$2" > "$tmp/test.c" || fail "$2"
    shift 2
    cc -std=c11 -O1 -Werror=return-type "$@" "$tmp/test.c" -o "$tmp/test"
}
stream() {
    "$package" lock "$catalog/$1" > "$tmp/lock"
    "$package" locked "$catalog/$1" "$tmp/lock" > "$tmp/$2"
}

cat > "$tmp/direct" <<'MK'
enum Mode { Empty, Active }
struct Block { mode: Mode, state: [u64; 3], data: [u8; 4], words: [u16; 2], used: usize, last: bool }
const ZERO: [u8; 4] = [0u8; 4];
const BYTES: [u8; 4] = b"ab\x00d";
const NUM: [u64; 3] = [12, 34u64, 56];
const ALIAS: [u64; 3] = NUM;
const HALVES: [u16; 2] = [0x1234u16; 2];
const ON: Mode = Mode::Active;
const FIRST: Block = Block { mode: Mode::Active, state: ALIAS, data: [0; 4], words: HALVES, used: usize::MAX, last: true };
const MAX: usize = usize::MAX;
const LOW: i32 = i32::MIN;
const HIGH: i64 = 9223372036854775807i64;
const LARGE: u128 = u128::MAX;
fn make() -> Block { FIRST }
fn read(x: &[u64; 3], y: &[u16;2]) -> u64 { x[2] + y[0] as u64 }
fn bytes(x: [u8; 4]) -> u8 { x[2] }
fn halves() -> [u16;2] { HALVES }
fn main() {
    let mut a = make();
    let b = FIRST;
    assert a.mode == ON && a.last;
    assert b.used == MAX && LOW == i32::MIN && HIGH == i64::MAX;
    assert LARGE == u128::MAX;
    a.words[1] ^= 1;
    a.state[1] = 10;
    assert b.state[1] == 34 && a.words[1] != b.words[1];
    let mut halves_copy = HALVES;
    let original = halves();
    halves_copy[0] += 1;
    assert halves_copy != original && HALVES[0] == 0x1234;
    let v = HALVES[1];
    assert v == 0x1234;
    assert read(&NUM, &HALVES) == 4716;
    assert bytes(BYTES) == 0 && BYTES[3] == 100 && ZERO[1] == 0;
    let mut x = [1u16;2];
    let n: Option<u16> = None;
    x[0] = match n { Some(vv) => vv, None => { assert true; 9 } };
    assert x[0] == 9;
}
MK

# Record constants declared in companion files can reference earlier
# fixed arrays in the module and its companion.
cat > "$tmp/modules" <<'MK'
mod words;
mod extra;
fn main() {
    assert words::initial() == 71;
    assert extra::initial() == 3;
}
#file words
const ZERO: [u8; 2] = [0;2];
pub fn initial() -> u32 {
    let fresh = EMPTY;
    let mut copy = EMPTY;
    copy.data[0] = 9;
    assert fresh.data[0] == 0;
    assert fresh.mode == Mode::Ready;
    return copy.state[0];
}
#file extra
const SEED: [u32;2] = [3,4];
pub fn initial() -> u32 { SEED[0] }
#spec words
enum Mode { Ready, Done }
struct Context { mode: Mode, data: [u8;2], state: [u32;2] }
const SEED: [u32;2] = [71,73];
const EMPTY: Context = Context { mode: Mode::Ready, data: ZERO, state: SEED };
pub fn initial() -> u32 ensures result == 71;
#spec extra
pub fn initial() -> u32 ensures result == 3;
MK
for tool in "$compiler" "$checked"; do
    for name in direct modules; do
        build "$tool" "$tmp/$name"
        "$tmp/test" || fail "$name"
    done
done
reject() {
    for tool in "$compiler" "$checked"; do
        code=0
        "$tool" < "$1" > "$tmp/bad.c" 2> "$tmp/error" || code=$?
        if [ "$code" -ne 1 ]; then cat "$1" >&2; fail "expected rejection"; fi
    done
}
while IFS= read -r source; do
    printf '%s\n' "$source" > "$tmp/bad"
    reject "$tmp/bad"
done <<'MK'
const X:[u16;1] = [65536]; fn main() {}
const X:[u16;2] = [1u32;2]; fn main() {}
const X:[u16;2] = [1;2u8]; fn main() {}
const X:[u16;2] = [1u16;1]; fn main() {}
const X:[u16;2] = [1u16;2,1]; fn main() {}
const X:[u16;2] = [65536 as% u16;2]; fn main() {}
const A:[u16;2] = [1;2]; const B:[u32;2] = A; fn main() {}
const A:[u16;2] = [1;2]; const B:[u16;1] = A; fn main() {}
const A:[u16;2] = B; const B:[u16;2] = A; fn main() {}
const A:[u32;2] = A; fn main() {}
const A:[u16;1] = [0]; fn f(x:&mut [u16]) {} fn main() { f(&mut A); }
const A:[u64;1] = [0]; fn f(x:&[u64;2]) {} fn main() { f(&A); }
const A:[u16;1] = [0]; fn f(x:[u16;2]) {} fn main() { f(A); }
const A:[u16;1] = [0]; fn f(x:&[u32]) {} fn main() { f(&A); }
const A:[u16;1] = [0]; fn main() { A[0] = 3; }
const A:[u16;1] = [0]; fn main() { let mut a:[u32;1] = A; }
const A:u64 = u32::MAX; fn main() {}
const A:u8 = u8::NO; fn main() {}
const A:i32 = -2147483649; fn main() {}
const A:i32 = 2147483648; fn main() {}
const A:usize = u64::MAX as usize; fn main() {}
enum A{One} enum B{One} struct T{x:A} const X:T=T{x:B::One}; fn main() {}
enum A{One} struct T{x:A} const X:T=T{x:A::Missing}; fn main() {}
enum A{One} struct T{x:A} const X:T=T{x:1}; fn main() {}
struct T{x:u16} const X:T=T{x:65536}; fn main() {}
struct T{x:u16} const X:T=T{x:1u32}; fn main() {}
struct T{x:u8} const X:T=T{x:3}; fn main() { let owner=X; let copy=owner; }
struct T{x:u8} const X:T=T{x:3}; fn main() { X.x=4; }
struct T{x:u8} const X:T=T{x:3}; fn f(t:&mut T) {} fn main() { f(&mut X); }
struct T{x:[u16;2]} const X:T=T{x:[1,2],x:[1,2]}; fn main() {}
struct T{x:[u16;2]} const X:T=T{x:[1;3]}; fn main() {}
struct T{x:[u16;2]} const X:T=T{x:[1u32,2]}; fn main() {}
struct T{x:[u16;2]} const X:T=T{x:missing}; fn main() {}
struct T{x:[u16;2]} const A:[u16;1]=[1]; const X:T=T{x:A}; fn main() {}
struct T{x:[u16;2]} const A:[u32;2]=[1,2]; const X:T=T{x:A}; fn main() {}
struct T{x:[u8;2]} const X:T=T{x:b"x"}; fn main() {}
struct T{x:u16} const X:T=T{y:1}; fn main() {}
struct T{x:u16} const X:T=T{}; fn main() {}
fn main() { let mut a=[0u8;1]; let n:Option<u8> = None; a[0]=match n { Some(v)=>v, None=>{ 1u32 } }; }
fn main() { let mut a=[0u8;1]; let n:Option<u8> = None; a[0]=match n { Some(v)=>v, None=>{ assert true; } }; }
MK
while IFS= read -r fault; do
    sed "$fault" "$tmp/modules" > "$tmp/bad"
    if cmp -s "$tmp/modules" "$tmp/bad"; then fail "$fault"; fi
    reject "$tmp/bad"
done <<'MK'
s/data: ZERO/data: SEED/
s/Mode::Ready, data/Mode::Unknown, data/
s/state: SEED/state: ZERO/
s/state: SEED/state: [1u32;3]/
MK

# Decode the public vectors in their original order into the exact
# stream accepted by the unmodified Makoto conformance executable.
awk '
function emit(s, i,a,b) {
    for(i=1; i<=length(s); i+=2) {
        a=index("0123456789abcdef",substr(s,i,1))
        b=index("0123456789abcdef",substr(s,i+1,1))
        if(a==0 || b==0) exit 1
        printf "%c",16*(a-1)+(b-1)
    }
}
$1=="\"op\":" {if(active || $2!~/^[123],$/) exit 1; active=1; printf "%c",$2+0}
$1=="\"input\":" {if(active!=1 || $2!~/^"[0-9a-f]+",$/) exit 1; active=2; emit(substr($2,2,length($2)-3))}
$1=="\"expected\":" {if(active!=2 || $2!~/^"[0-9a-f]+"$/) exit 1; active=0; emit(substr($2,2,length($2)-2)); n++}
END {if(active || n!=12) exit 1}' "$catalog/ml_kem/conformance/known_answers.json" > "$tmp/known.bin"
[ "$(wc -c < "$tmp/known.bin")" -eq 18036 ] || fail 'ML-KEM answer dimensions'
[ "$(wc -c < "$catalog/ml_dsa/conformance/known-answers.bin")" -eq 148031 ] || fail 'ML-DSA answer dimensions'
for library in ml_kem ml_dsa; do
    stream "$library" "$library"
    stream "$library/conformance" "$library.driver"
    cases=9
    answers=$tmp/known.bin
    if [ "$library" = ml_dsa ]; then
        cases=10
        answers=$catalog/ml_dsa/conformance/known-answers.bin
    fi
    [ "$(grep -c '^#\[test\]' "$tmp/$library")" -eq "$cases" ] || fail "$library test count"
    for tool in "$compiler" "$checked"; do
        build "$tool" "$tmp/$library" -DMAKOTO_TEST
        [ "$(grep -c '^f_[0-9][0-9]*_.*();$' "$tmp/test.c")" -eq "$cases" ] || fail "$library runner"
        "$tmp/test" </dev/null || fail "$library package"
        build "$tool" "$tmp/$library.driver"
        "$tmp/test" < "$answers" || fail "$library vectors"
    done
done
echo 'Constants passed in both modes, including two complete packages with 19 tests across their dependencies, 28 known answers and 44 compiler refusals'
