#!/bin/sh
set -eu
compiler=$1
package=$2
checked=$3
catalog=$4
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-words.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'fixed array regression failed (%s)\n' "$1" >&2; exit 1; }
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
"$package" source "$catalog/chacha20" > "$tmp/stream"
[ "$(grep -c '^#\[test\]' "$tmp/stream")" -eq 2 ] || fail 'test count'
exercise "$tmp/stream"

# Copies have separate backing storage. Borrowing and forwarding an
# array keeps its exact size even for a declared extent of zero.
cat > "$tmp/direct" <<'MK'
fn swap(src: [u32; 2]) -> [u32; 2]
    ensures result.len() == 2 && result[0] == src[1] && result[1] == src[0]
{ [src[1], src[0]] }
fn first(a: &[u32; 2]) -> u32 { a[0] }
fn change(a: &mut [u32; 2])
    ensures a[0] == old(a)[1] && a[1] == 5
{
    a[0] = a[1];
    a[1] = 5;
}
fn forward(a: &mut [u32; 2]) { change(&mut a); }
fn empty(a: &[u32; 0]) -> usize { a.len() }
fn main() {
    let mut a = [0x12345678u32, 0xfedcba98];
    let before = a;
    let saved = swap(before);
    forward(&mut a);
    assert first(&before) == 0x12345678;
    assert first(&a) == 0xfedcba98;
    assert a[1] == 5 && saved[1] == 0x12345678;
    let z: [u32; 0] = [];
    assert empty(&z) == 0;
}
MK
exercise "$tmp/direct"

cat > "$tmp/examples" <<'MK'
mod pair;
fn main() {}
#file pair
pub fn pair(x: [u32;2]) -> [u32;2] { [x[1], x[0]] }
pub fn bump(x: &mut [u32;2]) { x[0] += 1; }
#spec pair
pub fn pair(x: [u32;2]) -> [u32;2]
    ensures result[0] == x[1] && result[1] == x[0];
pub fn bump(x: &mut [u32;2])
    requires x[0] < u32::MAX
    ensures x[0] == old(x)[0] + 1 && x[1] == old(x)[1];
example pair([4,5]) == [5,4];
example pair([4,5]) != [4,5];
example bump([7,8] => [8,8]);
example bump([7,8] => [8,7]) != ();
MK
exercise "$tmp/examples"
[ "$(grep -c 'm_bool admitted=' "$tmp/test.c")" -eq 4 ] || fail 'example count'

trap_check() {
    sed "$3" "$tmp/$2" > "$tmp/mutant"
    if cmp -s "$tmp/mutant" "$tmp/$2"; then fail "$1 mutation"; fi
    build "$checked" "$tmp/mutant"
    status=0
    "$tmp/test" > "$tmp/error" 2>&1 || status=$?
    [ "$status" -eq 101 ] || fail "$1 expected trap"
}
trap_check old direct 's/old(a)\[1\]/old(a)[0]/'
trap_check result direct 's/result\[0\] == src\[1\]/result[0] == src[0]/'
trap_check bounds direct 's/a\[1\] = 5;/a[2] = 5;/'
trap_check value examples 's/== \[5,4\];/== [4,5];/'
trap_check state examples 's/=> \[8,7\]/=> [8,8]/'

reject() {
    for tool in "$compiler" "$checked"; do
        status=0
        printf '%s\n' "$2" | "$tool" > "$tmp/bad.c" 2>"$tmp/error" || status=$?
        [ "$status" -eq 1 ] || fail "$1 expected rejection"
    done
}
reject wrong-shared 'fn f(a: &[u32;2]) {} fn main() { let x = [1u32;3]; f(&x); }'
reject wrong-exclusive 'fn f(a: &mut [u32;2]) {} fn main() { let mut x = [1u32;1]; f(&mut x); }'
reject wrong-return 'fn f() -> [u32;3] { [1u32;2] } fn main() {}'
reject wrong-call 'fn f(a:[u32;1]) {} fn main() { let x = [1u32;2]; f(x); }'
reject wrong-copy 'fn main() { let x = [1u32;2]; let y:[u32;3] = x; }'
reject wrong-element 'fn f() -> [u32;2] { [1u8,2u8] } fn main() {}'
reject wrong-width 'fn f(a:&[u32;2]) {} fn main() { let x = [1u8;2]; f(&x); }'
reject wrong-result 'fn f() -> [u32;1] { [1u32] } fn main() { let y:[u32;2] = f(); }'
reject immutable 'fn f(x: &mut [u32;1]) {} fn main() { let y = [1u32;1]; f(&mut y); }'
reject bad-write 'fn f(x: &[u32;1]) { x[0] = 3; } fn main() {}'
reject wrong-forward 'fn f(x: &mut [u32;1]) {} fn g(y: &mut [u32;2]) { f(&mut y); } fn main() {}'
reject dynamic 'fn f(x: &[u32;2]) {} fn g(y: &[u32]) { f(&y); } fn main() {}'
reject dynamic-zero 'fn f(x: &[u32;0]) {} fn g(y: &[u32]) { f(&y); } fn main() {}'
reject subrange 'fn f(x: &[u32;1]) {} fn main() { let y = [1u32;2]; f(&y[0..1]); }'
reject alias 'fn f(a: &[u32;2], b: &mut [u32;2]) {} fn main() { let mut y = [1u32;2]; f(&y,&mut y); }'
reject too-large 'fn f(x: &[u32;65536]) {} fn main() {}'
echo 'Fixed u32 arrays passed in both modes, including 2 package tests, 4 examples, 5 runtime faults and 16 rejections'
