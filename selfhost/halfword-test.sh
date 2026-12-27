#!/bin/sh
set -eu
compiler=$1
package=$2
checked=$3
catalog=$4
export LC_ALL=C
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-halfword.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Halfword regression failed (%s)\n' "$1" >&2; exit 1; }
build() {
    "$1" < "$2" > "$tmp/test.c" || fail "$2"
    shift 2
    cc -std=c11 -O1 -Werror=return-type "$@" "$tmp/test.c" -o "$tmp/test"
}
exercise() {
    for tool in "$compiler" "$checked"; do
        build "$tool" "$1" -DMAKOTO_TEST
        "$tmp/test" </dev/null || fail "$1"
    done
}
stream() {
    "$package" lock "$catalog/$1" > "$tmp/lock"
    "$package" locked "$catalog/$1" "$tmp/lock" > "$tmp/$2"
}
for library in aes module_lattice; do
    stream "$library" "$library"
    stream "$library/conformance" "$library.driver"
    tests=5
    if [ "$library" = module_lattice ]; then tests=2; fi
    [ "$(grep -c '^#\[test\]' "$tmp/$library")" -eq "$tests" ] || fail "$library test count"
    exercise "$tmp/$library"
    [ "$(grep -c '^f_[0-9][0-9]*_.*();$' "$tmp/test.c")" -eq "$tests" ] || fail "$library runner"
done

# Feed each original driver directly. Use the known encryption vectors
# from aes_block and verify decryption of those vectors in a second pass.
awk 'BEGIN {
    print "105 196 224 216 106 123 4 48 216 205 183 128 112 180 197 90"
    print "221 169 124 164 134 76 223 224 110 175 112 160 236 13 113 145"
    print "142 162 183 202 81 103 69 191 234 252 73 144 75 73 96 137"
}' > "$tmp/vectors"
awk 'BEGIN {printf "%c",6} {
    for (i=0;i<2;i++) {
        printf "%c",8+8*NR
        for (j=0;j<32;j++) printf "%c",j
        for (j=1;j<=16;j++) printf "%c",i?$j:17*(j-1)
        for (j=0;j<16;j++) printf "%c",0
    }
}' "$tmp/vectors" > "$tmp/blocks"

# All ones at each available packing width. Width 12 also exercises
# the driver's reduction pass (4095 mod 3329 is 766).
awk 'BEGIN {
    for (w=1;w<=16;w++) {
        printf "%c",w
        x=2^w-1
        for (i=0;i<256;i++) printf "%c%c",x%256,int(x/256)
    }
}' > "$tmp/coefficients"
for tool in "$compiler" "$checked"; do
    build "$tool" "$tmp/aes.driver"
    "$tmp/test" < "$tmp/blocks" > "$tmp/out" || fail 'AES driver'
    awk 'NR==FNR {v[NR]=$0;next}
        NF!=80 {exit 1}
        FNR%2 {s=$1; for(i=2;i<=16;i++) s=s" "$i; if(s!=v[(FNR+1)/2]) exit 1}
        !(FNR%2) {for(i=17;i<=32;i++) if($i!=17*(i-17)) exit 1}
        END {if(FNR!=6) exit 1}' "$tmp/vectors" "$tmp/out" || fail 'AES vectors'
    build "$tool" "$tmp/module_lattice.driver"
    "$tmp/test" < "$tmp/coefficients" > "$tmp/out" || fail 'encoding driver'
    awk '{
        n=32*NR
        if (NF!=n+512) exit 1
        for (i=1;i<=n;i++) if ($i!=255) exit 1
        x=NR==12?766:2^NR-1
        for (i=n+1;i<=NF;i+=2) if ($i!=x%256 || $(i+1)!=int(x/256)) exit 1
    } END {if (NR!=16) exit 1}' "$tmp/out" || fail 'packing widths'
done

cat > "$tmp/direct" <<'MK'
#[derive(Copy)]
struct Pair { words: [u16; 2] }
fn swap(x: [u16; 2]) -> [u16; 2]
    ensures result[0] == x[1] && result[1] == x[0]
{ [x[1], x[0]] }
fn write(x: &mut [u16])
    requires x.len() == 1
    ensures x.len() == old(x).len() && x[0] == old(x)[0] + 1
{ x[0] += 1; }
fn forward(x: &mut [u16; 2]) {
    write(&mut x[1..2]);
    x[0] >>= 8;
}
fn first(x: &[u16]) -> u16 { x[0] }
fn empty(x: &[u16; 0]) -> usize { x.len() }
fn replace(x: &mut [u16]) -> u32 { x[0] = 9; 3 }
fn change(x: &mut u32) -> u32 { x = 9; 2 }
fn receive(x: &mut [u16], n: Option<u16>) -> bool {
    x[0] = match n { Some(v) => v, None => { return false; } };
    true
}
fn main() {
    let mut a = [65535u16, 3];
    let saved = a;
    let mut p = Pair { words: a };
    let before = p;
    forward(&mut p.words);
    assert a == saved && p != before;
    assert first(&p.words) == 255;
    a = swap(p.words);
    assert first(&a[1..2]) == 255 && a[0] == 4;
    p.words = [5;2];
    p.words[1] <<= 3u32;
    assert p.words[1] == 40 && a[1] == 255;
    a[0] <<= replace(&mut a);
    assert a[0] == 32;
    let mut n = 24u32;
    n >>= change(&mut n);
    assert n == 6;
    let ok = receive(&mut a, Some(65535u16));
    let miss = receive(&mut a, None);
    assert ok && !miss && a[0] == 65535;
    let z: [u16;0] = [];
    assert empty(&z) == 0;
    let x = [1u32, 2];
    let y = [1u32, 2];
    assert x == y;
}
MK
exercise "$tmp/direct"

cat > "$tmp/contract" <<'MK'
mod words;
fn main() {}
#file words
pub fn pair(x: [u16;2]) -> [u16;2] { [x[1], x[0]] }
pub fn bump(x: &mut [u16;2]) { x[0] += 1; }
pub fn head(x: &[u16;2]) -> u16 { x[0] }
#spec words
pub fn pair(x: [u16;2]) -> [u16;2]
    ensures result[0] == x[1] && result[1] == x[0];
pub fn bump(x: &mut [u16;2])
    requires x[0] < u16::MAX
    ensures x[0] == old(x)[0] + 1 && x[1] == old(x)[1];
pub fn head(x: &[u16;2]) -> u16
    ensures result == x[0];
example pair([4,5]) == [5,4];
example pair([4,5]) != [4,5];
example bump([7,8] => [8,8]);
example bump([7,8] => [8,7]) != ();
example head([65535,8]) == 65535;
example head([8,65535]) != 65535;
MK
exercise "$tmp/contract"
[ "$(grep -c 'm_bool admitted=' "$tmp/test.c")" -eq 6 ] || fail 'example count'
fault() {
    sed "$2" "$tmp/$1" > "$tmp/mutant"
    if cmp -s "$tmp/mutant" "$tmp/$1"; then fail "$2 absent"; fi
    build "$checked" "$tmp/mutant" -DMAKOTO_TEST
    code=0
    "$tmp/test" > "$tmp/out" 2> "$tmp/error" || code=$?
    [ "$code" -eq 101 ] || fail "$2 missed"
    [ ! -s "$tmp/out" ] || fail 'unexpected output before bounds check'
}
fault contract 's/== \[5,4\];/== [4,5];/'
fault contract 's/=> \[8,7\]/=> [8,8]/'
fault contract 's/== 65535;/== 65534;/'
fault direct 's/x\[0\] == old(x)\[0\] + 1/x[0] == old(x)[0] + 2/'
fault direct 's/result\[0\] == x\[1\]/result[0] == x[0]/'
fault direct 's/x\[1\.\.2\]/x[1..3]/'
fault direct 's/x\[0\] = match/x[2] = match/'
fault direct 's/<<= 3u32/<<= 15u32/'
fault direct 's/>>= 8;/>>= 16;/'
fault direct 's/>>= change(.*);/>>= 32u32;/'
cat > "$tmp/order" <<'MK'
fn pick() -> Option<u16> uses io { print_str("reached"); Some(9u16) }
fn main() uses io {
    let mut x = [1u16; 1];
    x[0] = match pick() { Some(v) => v, None => { return; } };
}
MK
fault order 's/x\[0\]/x[1]/'
reject() {
    for tool in "$compiler" "$checked"; do
        code=0
        printf '%s\n' "$1" | "$tool" > "$tmp/bad.c" 2> "$tmp/error" || code=$?
        [ "$code" -eq 1 ] || fail "accepted $1"
    done
}
while IFS= read -r source; do reject "$source"; done <<'MK'
fn f(a: &[u16;2]) {} fn main() { let x = [1u16;3]; f(&x); }
fn f(a: &mut [u16;2]) {} fn main() { let mut x = [1u16;1]; f(&mut x); }
fn f() -> [u16;3] { [1u16;2] } fn main() {}
fn f(a:[u16;1]) {} fn main() { let x = [1u16;2]; f(x); }
fn main() { let x = [1u16;2]; let y:[u16;3] = x; }
fn f() -> [u16;2] { [1u8,2u8] } fn main() {}
fn f(a:&[u16;2]) {} fn main() { let x = [1u32;2]; f(&x); }
fn f() -> [u16;1] { [1u16] } fn main() { let y:[u16;2] = f(); }
fn f(x: &mut [u16;1]) {} fn main() { let y = [1u16;1]; f(&mut y); }
fn f(x: &[u16;1]) { x[0] = 3; } fn main() {}
fn f(x: &mut [u16;1]) {} fn g(y: &mut [u16;2]) { f(&mut y); } fn main() {}
fn f(x: &[u16;2]) {} fn g(y: &[u16]) { f(&y); } fn main() {}
fn f(x: &[u16;0]) {} fn g(y: &[u16]) { f(&y); } fn main() {}
fn f(x: &[u16;1]) {} fn main() { let y = [1u16;2]; f(&y[0..1]); }
fn f(a: &[u16;2], b: &mut [u16;2]) {} fn main() { let mut y = [1u16;2]; f(&y,&mut y); }
fn f(x: &[u16;65536]) {} fn main() {}
fn f(x: &[u16]) -> &[u16] { &x } fn main() {}
fn main() { let mut x = [1u16;3]; let y: &mut [u16] = &mut x; }
fn main() { let x: [u16;3] = [65536;3]; }
fn main() { let x = [1u16;2]; let y = [1u32;2]; assert x == y; }
fn main() { let x = [1u16;2]; let y = [1u16;1]; assert x != y; }
fn main() { let mut x = [1u16;2]; x[0] <<= 1u16; }
fn main() { let mut x = 12u16; x >>= 1u16; }
fn main() { let mut x = true; x <<= 1u32; }
fn main() { let x = [1u16;2]; let n: Option<u16> = None; x[0] = match n { Some(v) => v, None => 0 }; }
fn main() { let mut x = [1u16;2]; let n: Option<u8> = None; x[0] = match n { Some(v) => v, None => 0 }; }
fn main() { let mut x = [1u16;2]; let n: Option<u16> = None; x[0] = match n { Some(v) => v }; }
fn f(x: Option<missing::Word>) {} fn main() {}
MK
echo 'Fixed u16 arrays passed in both modes, including 7 library tests, 2 conformance drivers, 6 examples, 11 runtime traps and 28 rejections'
