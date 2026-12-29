#!/bin/sh
set -eu
compiler=$1
package=$2
checked=$3
catalog=$4
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-utf8.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'utf8 regression failed (%s)\n' "$1" >&2; exit 1; }
build() {
    "$1" < "$2" > "$tmp/test.c" || fail "$2"
    cc -std=c11 -O1 -Werror=return-type "$tmp/test.c" -o "$tmp/test" "$3"
}
"$package" source "$catalog/simdutf8" > "$tmp/original"
[ "$(grep -c '^#\[test\]' "$tmp/original")" -eq 2 ] || fail 'test count'
for tool in "$compiler" "$checked"; do
    build "$tool" "$tmp/original" -DMAKOTO_TEST
    "$tmp/test" || fail 'original tests'
done
[ "$(grep -c 'm_bool admitted=' "$tmp/test.c")" -eq 4 ] || fail 'contract examples'

# A separate driver exercises all 8-bit and 16-bit inputs with a
# nonzero starting index, plus boundaries that need 3 or 4 bytes.
cat > "$tmp/driver" <<'MK'
fn main() {
    let mut pair = [255u8; 4];
    let mut i = 0u32;
    while i < 65536 decreases 65536 - i {
        let a = (i >> 8) as u8;
        let b = i as% u8;
        pair[1] = a;
        pair[2] = b;
        if a == 0 {
            let one = simdutf8::valid_utf8(&pair, 2, 3);
            assert one == (b < 128);
        }
        let actual = simdutf8::valid_utf8(&pair, 1, 3);
        let ascii = a < 128 && b < 128;
        let multibyte = a >= 194 && a <= 223 && b >= 128 && b <= 191;
        assert actual == (ascii || multibyte);
        i += 1;
    }
    let data = [
        0xe0u8, 0xa0, 0x80, 0xe0, 0x9f, 0xbf,
        0xed, 0x9f, 0xbf, 0xed, 0xa0, 0x80,
        0xf0, 0x90, 0x80, 0x80, 0xf0, 0x8f, 0xbf, 0xbf,
        0xf4, 0x8f, 0xbf, 0xbf, 0xf4, 0x90, 0x80, 0x80,
    ];
    let first_three = simdutf8::valid_utf8(&data, 0, 3);
    let overlong = simdutf8::valid_utf8(&data, 3, 6);
    let below = simdutf8::valid_utf8(&data, 6, 9);
    let surrogate = simdutf8::valid_utf8(&data, 9, 12);
    let first_four = simdutf8::valid_utf8(&data, 12, 16);
    let too_short = simdutf8::valid_utf8(&data, 16, 20);
    let maximum = simdutf8::valid_utf8(&data, 20, 24);
    let outside = simdutf8::valid_utf8(&data, 24, 28);
    assert first_three && !overlong && below && !surrogate;
    assert first_four && !too_short && maximum && !outside;
}
MK
sed -e "/^fn main() {}$/r $tmp/driver" -e '/^fn main() {}$/d' "$tmp/original" > "$tmp/bounds"
grep -q 'while i < 65536' "$tmp/bounds" || fail 'driver insertion'
for tool in "$compiler" "$checked"; do
    build "$tool" "$tmp/bounds" -UMAKOTO_TEST
    "$tmp/test" || fail 'input boundaries'
done

trap_check() {
    sed "$2" "$tmp/original" > "$tmp/mutant"
    if cmp -s "$tmp/original" "$tmp/mutant"; then fail "$1 mutation"; fi
    build "$checked" "$tmp/mutant" -DMAKOTO_TEST
    status=0
    "$tmp/test" > "$tmp/log" 2>&1 || status=$?
    [ "$status" -eq 101 ] || fail "$1 expected fault"
}
trap_check positive 's/valid_utf8(b"abc", 1, 3) == true/valid_utf8(b"abc", 1, 3) == false/'
trap_check negative 's/valid_utf8(\[0x80\], 0, 1) != true/valid_utf8([0x80], 0, 1) != false/'
trap_check model 's/ensures result == accepts(/ensures result != accepts(/'
trap_check block 's/ensures result == block_ok(/ensures result != block_ok(/'
trap_check termination '/^#spec /,$ s/decreases end - at/decreases end/'
trap_check nested '/^#spec /,$ s/let p1 = (word <<% 8)/let p1 = (word <<% 64)/'

reject() {
    status=0
    printf '%s\n' "$2" | "$checked" > "$tmp/bad.c" 2>"$tmp/err" || status=$?
    [ "$status" -eq 1 ] || fail "$1 expected rejection"
}
head='mod m; fn main() {} #file m pub fn id(x: u64) -> u64 { x } #spec m pub fn id(x: u64) -> u64;'
reject model-cycle "$head spec fn f(x: u64) -> u64 { let n = n +% x; n }"
reject model-shadow "$head spec fn f(x: u64) -> u64 { let x = 1u64; x }"
reject model-mut "$head spec fn f(x: u64) -> u64 { let mut y = x; y }"
reject model-width "$head spec fn f(x: u64) -> u64 { let low = x & 1u32; low }"
reject model-effect "$head spec fn f(x: u64) -> u64 { let n = id(x); n }"
reject model-empty "$head spec fn f(x: u64) -> u64 { let n = x; }"
reject model-nested "$head spec fn f(x: u64) -> u64 { if true { x } else { let b = false; b } }"
reject model-escape "$head spec fn f(x: u64) -> u64 { if true { let y = x; y } else { y } }"
reject model-subexpression "$head spec fn f(x: u64) -> u64 { (let y = x; y) }"
# A branch-local may hide an outer variable. Its initializer still
# sees the outer binding and the outer value survives the branch.
printf '%s\n' 'fn main() { let x = 1u64; let y = if false { 2u64 } else { let x = 3u64; x }; assert x == 1; assert y == 3; }' > "$tmp/shadow"
for tool in "$compiler" "$checked"; do
    build "$tool" "$tmp/shadow" -Werror=return-type
    "$tmp/test" || fail 'branch shadow'
done
reject ordinary-shadow 'fn main() { let x = true; let y = if true { 2u64 } else { let x = x + 2u64; x }; }'
reject ordinary-width 'fn main() { let x = if true { 0u64 } else { let y = 1u32; y }; }'
reject ordinary-escape 'fn main() { let x = if true { 0u64 } else { let y = 1u64; y }; assert y == x; }'
echo 'UTF-8 package passed 2 tests, 4 examples, all single bytes and pairs, 6 contract mutations and 12 rejection controls'
