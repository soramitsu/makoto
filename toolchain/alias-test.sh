#!/bin/sh
set -eu
compiler=$1
package=$2
checked=$3
catalog=$4
export LC_ALL=C
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-aliases.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Array alias regression failed (%s)\n' "$1" >&2; exit 1; }
build() {
    "$1" < "$2" > "$tmp/test.c" || fail "$2"
    shift 2
    cc -std=c11 -O1 -Werror=return-type "$@" "$tmp/test.c" -o "$tmp/test"
}
cat > "$tmp/direct" <<'MK'
type Bytes = [u8; 2];
type Halves = [u16; 2];
type Words = [u32; 2];
type Values = [u64; 2];
#[derive(Copy)]
struct Group { bytes: Bytes, halves: Halves, words: Words, values: Values }
const TWO: Bytes = b"xy";
const ROW: Values = [5, 6];
const HIGH: Values = [9, 10];
const INIT: Group = Group { bytes: TWO, halves: [7, 8], words: [11, 12], values: ROW };
fn replace(a: &mut Halves) { a[1] = 999; }
fn add(w: &Words) -> u32 { w[0] + w[1] }
fn select(first: bool, x: Values, y: Values) -> Values {
    let picked = if first { x } else { y };
    picked
}
fn choose(first: bool, x: Group, y: Group) -> Group {
    return if first { x } else { y };
}
fn main() {
    let mut a = INIT;
    let b = a;
    replace(&mut a.halves);
    let c = choose(false, a, b);
    assert a.halves[1] == 999 && c.halves[1] == 8;
    assert a.bytes[0] == 120 && add(&a.words) == 23;
    let mut x: Values = ROW;
    x[0] += 1;
    assert x != ROW && c.values == ROW;
    assert select(true, ROW, HIGH) != select(false, ROW, HIGH);
    assert select(false, ROW, HIGH) == HIGH;
    let mut y: Words = [0; 2];
    y[0] = 13;
    assert add(&y) == 13;
}
MK
cat > "$tmp/modules" <<'MK'
mod first;
mod other;
fn main() {
    let a = first::row();
    let b = other::row();
    assert a[1] == 9 && b[2] == 3;
}
#file first
type Row = [u64; 2];
pub fn row() -> Row { [7, 9] }
#file other
type Row = [u64; 3];
fn model() -> Row { [1, 2, 3] }
pub fn row() -> Row { model() }
#spec first
spec fn model() -> Row { [7, 9] }
pub fn row() -> Row ensures result == model();
#spec other
pub fn row() -> Row ensures result[2] == 3;
MK
refusals=0
for tool in "$compiler" "$checked"; do
    for file in direct modules; do
        build "$tool" "$tmp/$file"
        "$tmp/test" </dev/null || fail "$file"
    done
    while IFS= read -r text; do
        code=0
        printf '%s\n' "$text" | "$tool" >"$tmp/bad.c" 2>"$tmp/err" || code=$?
        [ "$code" -eq 1 ] || fail "accepted $text"
        refusals=$((refusals+1))
    done <<'MK'
type Vec = [u8; 2]; fn main() {}
type A = [u8; 2]; type A = [u8; 2]; fn main() {}
type A = A; fn main() {}
type A = [u8; 2]; type B = A; fn main() {}
type A = bool; fn main() {}
type A = [bool; 2]; fn main() {}
type A = [u64; 65536]; fn main() {}
type A = [u32; 3u16]; fn main() {}
type A = [u64]; fn main() {}
type A = &mut [u8; 2]; fn main() {}
type A = [u8; 2]; struct A {i: u8} fn main() {}
type A = [u16; 2]; enum A { First } fn main() {}
type A = [u64; 2]; const T: A = [0; 3]; fn main() {}
type A = [u64; 2]; fn main() { let x: A = [1u8; 2]; }
type A = [u64; 2]; fn main() { let x: A = [1; 1]; }
type A = [u64; 2]; fn f(x:A) {} fn main() { f([0u64;3]); }
type A = [u64; 2]; fn f() -> A { [0u64;3] } fn main() {}
type A = [u32; 2]; fn f(x:&A) {} fn main() { let b = [1u32;3]; f(&b); }
type A = [u16; 2]; fn f(x:&mut A) {} fn main() { let b = [1u16;2]; f(&mut b); }
type A = [u32; 2]; fn f(x:&A,y:&mut A) {} fn main() { let mut b = [0u32;2]; f(&b,&mut b); }
type A = [u64; 2]; fn main() { let a: A = [1;2]; let b = [1u64;3]; let c = if true { a } else { b }; }
type A = [u64; 2]; fn main() { let a: A = [1;2]; let b = [1u32;2]; assert a == b; }
type A = [u64; 2]; const B: A = [1,2]; fn main() { let a: A = B; assert a < B; }
type A = [u64; 2]; const B: A = [1,2]; fn main() { let a = [1u64;3]; assert a == B; }
type A = [u64; 2]; struct Q{v:A} fn main() { let x = Q {v:[1,2]}; let y = x; }
mod a; mod b; fn main() {} #file a type A = [u64; 2]; #file b fn local(x: A) {}
mod a; fn main() {} #file a type A = [u8; 2]; fn f() -> A { [0;2] } #spec a spec fn f() -> A { [0;2] }
MK
done
stream() {
    "$package" lock "$catalog/$1" > "$tmp/lock"
    "$package" locked "$catalog/$1" "$tmp/lock" > "$tmp/library"
}
for name in curve25519_dalek x25519_dalek ed25519_dalek k256 sm2; do
    examples=0
    case $name in
        curve25519_dalek) count=7 ;;
        x25519_dalek) count=8 ;;
        ed25519_dalek) count=20; examples=20 ;;
        k256) count=2 ;;
        sm2) count=5; examples=4 ;;
    esac
    stream "$name"
    [ "$(grep -c '^#\[test\]' "$tmp/library")" -eq "$count" ] || fail "$name tests"
    for tool in "$compiler" "$checked"; do
        build "$tool" "$tmp/library" -DMAKOTO_TEST
        [ "$(grep -c '^f_[0-9][0-9]*_.*();$' "$tmp/test.c")" -eq "$count" ] || fail "$name runner"
        if [ "$tool" = "$checked" ] && [ "$examples" -ne 0 ]; then
            [ "$(grep -c '^m_bool admitted=1;' "$tmp/test.c")" -eq "$examples" ] || fail "$name examples"
        fi
        "$tmp/test" </dev/null || fail "$name"
    done
done

printf 'Array aliases passed in both modes for five packages, 42 tests including dependencies, 24 checked examples and %d refusals\n' "$refusals"
