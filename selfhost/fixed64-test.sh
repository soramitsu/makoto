#!/bin/sh
set -eu
compiler=$1
package=$2
checked=$3
catalog=$4
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-fixed64.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'fixed u64 regression failed (%s)\n' "$1" >&2; exit 1; }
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
for name in keccak poly1305; do
    "$package" source "$catalog/$name" > "$tmp/$name"
    [ "$(grep -c '^#\[test\]' "$tmp/$name")" -eq 1 ] || fail "$name tests"
    exercise "$tmp/$name"
done

# The original conformance packages include both published vectors and
# byte-driven batch entry points. Execute every batch in the two modes.
batches() {
    "$package" source "$catalog/$1" > "$tmp/library"
    exercise "$tmp/library"
    "$package" source "$catalog/$1/conformance" > "$tmp/$1"
    [ "$(grep -c '^#\[test\]' "$tmp/$1")" -eq "$2" ] || fail "$1 tests"
    exercise "$tmp/$1"
    for mode in regular guarded; do
        tool=$compiler
        if [ "$mode" = guarded ]; then tool=$checked; fi
        "$tool" < "$tmp/$1" > "$tmp/main.c" || fail "$1 compile"
        cc -std=c11 -O1 -Werror=return-type "$tmp/main.c" -o "$tmp/run"
        i=0
        while [ "$i" -lt "$3" ]; do
            printf '%b' "\\0$(printf '%03o' "$i")" | "$tmp/run"
            i=$((i + 1))
        done > "$tmp/$mode"
        awk -v rows="$(($3 * 16))" '
            NF != 32 { exit 1 }
            { for (i = 1; i <= NF; ++i) if ($i !~ /^[0-9]+$/ || $i > 255) exit 1 }
            END { if (NR != rows) exit 1 }
        ' "$tmp/$mode" || fail "$1 batch shape"
        printf '\377' | "$tmp/run" > "$tmp/out"
        [ ! -s "$tmp/out" ] || fail "$1 out-of-range"
        "$tmp/run" </dev/null > "$tmp/out"
        [ ! -s "$tmp/out" ] || fail "$1 missing input"
    done
    cmp "$tmp/regular" "$tmp/guarded" || fail "$1 batch mismatch"
}
batches sm4 1 20
batches polyval 2 24

cat > "$tmp/direct" <<'MK'
const TABLE: [u64; 2] = [0xffffffff00000000, 0xffffffffffffffff];
#[derive(Copy)] struct T { cells: [u64; 2] }
fn swap(a: [u64; 2]) -> [u64; 2]
    ensures result.len() == 2 && result[0] == a[1] && result[1] == a[0]
{ [a[1], a[0]] }
fn touch(x: &mut T)
    ensures x.cells[0] == old(x).cells[1] && x.cells[1] == old(x).cells[1]
{
    x.cells[0] = x.cells[1];
}
fn load(x: &[u64; 2]) -> u64 { x[0] }
fn update(x: &mut [u64; 2]) { x[1] ^= 0xffff_ffff_ffff_ffff; }
fn main() {
    let mut a = TABLE;
    let before = a;
    let mut t = T { cells: a };
    let u = t;
    touch(&mut t);
    assert t != u;
    assert load(&t.cells) == u64::MAX;
    update(&mut t.cells);
    assert t.cells[1] == 0 && u.cells[1] == u64::MAX;
    let result_array = swap(a);
    a[0] |= 1;
    a[1] &= 255;
    assert a[1] == 255 && result_array[0] == u64::MAX;
    assert result_array[1] == before[0] && before[0] == TABLE[0];
    a = [0u64; 2];
    assert a[0] == 0 && a[1] == 0;
    t.cells = before;
    assert t == u;
}
MK
exercise "$tmp/direct"
cat > "$tmp/examples" <<'MK'
mod pair;
fn main() {}
#file pair
pub fn pair(x: [u64;2]) -> [u64;2] { [x[1],x[0]] }
pub fn bump(x: &mut [u64;2]) { x[0] += 1; }
#spec pair
pub fn pair(x: [u64;2]) -> [u64;2]
    ensures result[0] == x[1] && result[1] == x[0];
pub fn bump(x: &mut [u64;2])
    requires x[0] < u64::MAX
    ensures x[0] == old(x)[0] + 1 && x[1] == old(x)[1];
example pair([4,5]) == [5,4];
example pair([4,5]) != [4,5];
example bump([7,8] => [8,8]);
example bump([7,8] => [8,7]) != ();
example bump([7u64; 2] => [8,7]);
example bump([7,7] => [8u64; 2]) != ();
MK
exercise "$tmp/examples"
[ "$(grep -c 'm_bool admitted=' "$tmp/test.c")" -eq 6 ] || fail 'example count'

trap_check() {
    sed "$3" "$tmp/$2" > "$tmp/mutant"
    if cmp -s "$tmp/mutant" "$tmp/$2"; then fail "$1 mutation"; fi
    build "$checked" "$tmp/mutant"
    status=0
    "$tmp/test" > "$tmp/error" 2>&1 || status=$?
    [ "$status" -eq 101 ] || fail "$1 expected trap"
}
trap_check repeat examples 's/\[7u64; 2\]/[9u64; 2]/'
trap_check pre keccak 's/requires n < 64/requires n < 1/'
trap_check post polyval 's/result == (start <= end/result != (start <= end/'
trap_check snapshot direct 's/old(x).cells\[1\]/old(x).cells[0]/'
trap_check result direct 's/result\[0\] == a\[1\]/result[0] == a[0]/'
trap_check bounds direct 's/a\[0\] |= 1/a[2] |= 1/'
trap_check table direct 's/== TABLE\[0\]/== TABLE[2]/'
trap_check value examples 's/== \[5,4\];/== [4,5];/'
trap_check transition examples 's/=> \[8,7\]/=> [8,8]/'

reject() {
    for tool in "$compiler" "$checked"; do
        status=0
        printf '%s\n' "$2" | "$tool" > "$tmp/bad.c" 2>"$tmp/error" || status=$?
        [ "$status" -eq 1 ] || fail "$1 expected rejection"
    done
}
reject short 'const T:[u64;2]=[1]; fn main() {}'
reject long 'const T:[u64;1]=[1,2]; fn main() {}'
reject extra 'const T:[u64;1]=[0x1_0000_0000_0000_0000u128]; fn main() {}'
reject narrow 'const T:[u64;1]=[2u32]; fn main() {}'
reject huge 'const T:[u64;1]=[18446744073709551616]; fn main() {}'
reject const-mut 'const T:[u64;1]=[1]; fn f(a:&mut [u64;1]) {} fn main() { f(&mut T); }'
reject wrong-copy 'const T:[u64;1]=[1]; fn main() { let x:[u64;2]=T; }'
reject immutable 'fn f(x:&[u64;1]) { x[0] ^= 1; } fn main() {}'
reject mixed 'fn main() { let mut a=[0u64;1]; a[0] &= 1u8; }'
reject loan 'fn f(x:&mut [u64;1]) {} fn main() { let mut a=[1u64;2]; let mut b=a; f(&mut b); }'
reject alias 'fn f(x:&mut [u64;1],y:&[u64;1]) {} fn main() { let mut a=[1u64;1]; f(&mut a,&a); }'
reject wrong-return 'fn f() -> [u64;2] { [1u64] } fn main() {}'
reject wrong-call 'fn f(x:[u64;1]) {} fn main() { let y=[1u64;2]; f(y); }'
reject wrong-field 'struct T{x:[u64;2]} fn main() { let s=T{x:[1u64;1]}; }'
reject wrong-assignment 'struct T{x:[u64;2]} fn f(s:&mut T) { s.x = [1u64;1]; } fn main() {}'
reject mixed-match 'fn main() uses io { let b = match read_byte() { Some(v) => v as usize, None => 1u8, }; }'
echo 'Fixed u64 arrays passed for four packages, 5 tests, 704 batch cases, 6 examples, 9 runtime faults and 16 rejections'
