#!/bin/sh
# Run the original codec program and tests with both compiler entries.
# Mutate only isolated streams, checking both exit status and diagnostics.
set -eu
seed=${1:?supply a bootstrap compiler}
here=$(dirname "$0")
src=${CODEC_SRC:-"$here/../examples/codec/src"}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-codec.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM

if [ "$#" -eq 2 ]; then
    checked=$2
else
    cp -R "$here/src" "$tmp/checked"
    sed 's/::compile;/::compile_checked;/;s/return compile(/return compile_checked(/' \
        "$here/src/main.mkt" > "$tmp/checked/main.mkt"
    sh "$here/input.sh" "$tmp/checked" compiler statements expr storage scan modules symbols tokens number emit lex > "$tmp/driver"
    "$seed" < "$tmp/driver" > "$tmp/checked.c"
    "${CC:-cc}" -std=c11 -O2 -Werror=return-type "$tmp/checked.c" -o "$tmp/compiler"
    checked=$tmp/compiler
fi

run() {
    label=$1
    expected=$2
    shift 2
    "${CC:-cc}" -std=c11 -O2 -Werror=return-type "$@" "$tmp/program.c" -o "$tmp/program"
    code=0
    "$tmp/program" > "$tmp/out" 2> "$tmp/err" || code=$?
    if [ "$code" -ne "$expected" ]; then
        cat "$tmp/err" >&2
        printf '%s returned %d, expected %d\n' "$label" "$code" "$expected" >&2
        exit 1
    fi
    if [ "$expected" -eq 101 ]; then grep -q 'Makoto runtime check failed' "$tmp/err"; fi
}

reject() {
    code=0
    printf '%s\n' "$2" | "$checked" > "$tmp/bad.c" 2> "$tmp/err" || code=$?
    if [ "$code" -ne 1 ]; then
        printf '%s expected compiler refusal, got status %d\n' "$1" "$code" >&2
        exit 1
    fi
}

sh "$here/input.sh" "$src" codec wire > "$tmp/input"
printf '48879\n52 18\n' > "$tmp/expected"
for compiler in "$seed" "$checked"; do
    "$compiler" < "$tmp/input" > "$tmp/program.c"
    run codec 0
    cmp "$tmp/expected" "$tmp/out"
    run codec-tests 0 -DMAKOTO_TEST
    [ ! -s "$tmp/out" ]
done

# Exercise both directions of the codec and every lemma for all 16-bit
# words. Keep the implementation and both companions byte-for-byte.
cat > "$tmp/all" <<'MKT'
mod codec;
mod wire;
use codec::encode;
use codec::decode;
use codec::encode_decode;
use wire::round_trip;
fn main() {
    let mut i: usize = 0;
    while i < 65536
        invariant i <= 65536
        decreases 65536 - i
    {
        let n: u16 = i as u16;
        assert round_trip(n) == n;
        let a = encode(n);
        assert a[0] as usize == i % 256;
        assert a[1] as usize == i / 256;
        assert decode(a) == n;
        proof { encode_decode(a[0] as int, a[1] as int); }
        i += 1;
    }
}
MKT
sed -n '/^#file codec/,$p' "$tmp/input" >> "$tmp/all"
"$checked" < "$tmp/all" > "$tmp/program.c"
run exhaustive 0
[ ! -s "$tmp/out" ]

# Vary arity and extent, including an empty result. Aggregates copy at
# the call boundary, and taking a mutable loan of the copy is independent.
"$checked" > "$tmp/program.c" <<'MKT'
fn triple(x: u8) -> [u8; 3]
    ensures result.len() == 3 && result[1] == x
{
    [1, x, 3]
}
fn copy(b: [u8; 3]) -> [u8; 3] { return b; }
fn empty() -> [u8; 0] { [] }
fn change(b: &mut [u8]) { b[1] = 9; }
fn main() {
    let a = copy(triple(2));
    let mut b: [u8; 3] = copy(a);
    change(&mut b);
    assert a[1] == 2 && b[1] == 9;
    let c = copy([3, 4, 5]);
    assert c[1] == 4;
    let d = empty();
    assert d.len() == 0;
    let v: u16 = 0xFFFFu16;
    assert v == u16::MAX;
    assert v >> 15 == 1;
    let x: Option<u16> = Some(1u16 << 15);
    assert x == Some(32768);
}
MKT
run arrays 0

for mutation in \
    's/ensures result\[0\] ==/ensures result[0] !=/' \
    's/ensures result\[1\] ==/ensures result[1] !=/' \
    's/ensures result == decode_spec/ensures result != decode_spec/' \
    's/ensures result == x/ensures result != x/' \
    's/encode_spec(x)\[0\]/encode_spec(x)[2]/' \
    's/0 <= x < 65536/0 <= x < 1/' \
    's/256) == x by/256) != x by/' \
    's/== \[lo, hi\]/== [hi, lo]/'
do
    sed "$mutation" "$tmp/all" > "$tmp/changed"
    if cmp -s "$tmp/all" "$tmp/changed"; then exit 1; fi
    "$checked" < "$tmp/changed" > "$tmp/program.c"
    run "$mutation" 101
done

for value in '1u16 << 16' '1u16 >> 16' '32768u16 << 1' 'u16::MAX + 1' '65536u32 as u16'; do
    printf 'fn main() { let x: u16 = %s; }\n' "$value" | "$seed" > "$tmp/program.c"
    run "$value" 101
done
for mutation in \
    's/Seq::empty/Seq::other/' \
    's/\.push(x/.drop(x/' \
    's/encode_spec(x)\[1\]/encode_spec(x)[false]/' \
    's/== \[lo, hi\]/== [true, hi]/' \
    's/-> \[u8; 2\]/-> [u8; 1]/' \
    's/\[0\] as u16/[0] as u8/'
do
    sed "$mutation" "$tmp/all" > "$tmp/changed"
    if cmp -s "$tmp/all" "$tmp/changed"; then exit 1; fi
    reject "$mutation" "$(cat "$tmp/changed")"
done
reject width 'fn main() { let x: u16 = 65536u16; }'
reject shift 'fn main() { let x: u16 = 1u16 << 8u16; }'
reject bad-element 'fn f() -> [u8; 1] { [true] } fn main() {}'
reject bad-return 'fn f() -> [u8; 2] { [1] } fn main() {}'
reject bad-local 'fn f() -> [u8; 2] { [1,2] } fn main() { let a: [u8; 1] = f(); }'
reject bad-arg 'fn f(a: [u8; 2]) {} fn main() { f([1]); }'
reject bad-inferred 'fn f() -> [u8; 1] { [1] } fn g(a: [u8; 2]) {} fn main() { let v = f(); g(v); }'
reject mutable 'fn f(a: [u8; 2]) { a[0] = 5; } fn main() {}'
reject seq-exec 'fn f() -> Seq<int> { Seq::empty() } fn main() {}'
reject cycle 'mod x; mod y; fn main() {} #file x use y::two; pub fn one() {} #file y use x::one; pub fn two() {}'
reject qualified-cycle 'mod x; mod y; fn main() {} #file x pub fn one() { y::two(); } #file y use x::one; pub fn two() {}'
reject self-import 'mod x; fn main() {} #file x use x::one; pub fn one() {}'
printf 'Makoto codec, fixed byte-array and sequence model tests passed (all 65536 words)\n'
