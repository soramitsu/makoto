#!/bin/sh
# Run the original divrem program and tests with both compiler entries.
# Mutate only isolated streams, checking both exit status and diagnostics.
set -eu
seed=${1:?supply a bootstrap compiler}
here=$(dirname "$0")
src=${DIVREM_SRC:-"$here/../examples/divrem/src"}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-divrem.XXXXXXXX")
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

sh "$here/input.sh" "$src" divrem > "$tmp/input"
printf '%s\n' -3 -1 -3 1 undefined undefined undefined > "$tmp/expected"
for compiler in "$seed" "$checked"; do
    "$compiler" < "$tmp/input" > "$tmp/program.c"
    run divrem 0
    cmp "$tmp/expected" "$tmp/out"
    run divrem-tests 0 -DMAKOTO_TEST
    [ ! -s "$tmp/out" ]
done

# The example declares the proof without invoking it. Add a caller to
# the framed input and exercise both branches, including the one pair
# whose mathematical quotient is outside the signed machine range.
sed -e '/use divrem::rem;/a\
use divrem::truncation;
' -e '/    show(quot(-7, 2));/i\
    proof {\
        truncation(-7, 2); truncation(7, -2); truncation(-7, -2);\
        truncation(0, i32::MIN); truncation(i32::MIN, -1);\
        truncation(i32::MAX, i32::MIN); truncation(i32::MIN, i32::MAX);\
    }\
    assert quot(i32::MIN, 1) == Some(i32::MIN);\
    assert rem(i32::MIN, i32::MAX) == Some(-1);
' "$tmp/input" > "$tmp/with-proof"
"$checked" < "$tmp/with-proof" > "$tmp/program.c"
run extrema 0
cmp "$tmp/expected" "$tmp/out"
for mutation in \
    's/truncation(-7, 2)/truncation(-7, 0)/' \
    's/assert tquot(x, y) ==/assert tquot(x, y) !=/' \
    's/if x >= 0 { x \/ y }/if x >= 0 { 0 }/' \
    's/ensures abs(trem(x, y)) </ensures abs(trem(x, y)) >/' \
    's/q == tquot(x, y)/q != tquot(x, y)/' \
    's/r == trem(x, y)/r != trem(x, y)/' \
    's/None => !defined/None => defined/'
do
    sed "$mutation" "$tmp/with-proof" > "$tmp/changed"
    if cmp -s "$tmp/with-proof" "$tmp/changed"; then exit 1; fi
    "$checked" < "$tmp/changed" > "$tmp/program.c"
    run "$mutation" 101
done

# Arithmetic operators on signed machine words truncate toward zero.
# Specification expressions lift operands before Euclidean division.
"$checked" > "$tmp/program.c" <<'MKT'
fn check_div(x: i32, y: i32)
    requires x == -7 && y == -2
    requires x / y == 4 && x % y == 1
    requires (x as int) / 2 == -4 && (x as int) % 2 == 1
    requires i32::MAX + 1 == 2147483648 && -i32::MIN == 2147483648
    ensures x == (x / y) * y + (x % y)
{
    assert x / y == 3;
    assert x % y == -1;
}
fn main() {
    let mut x: i32 = -2147483648;
    assert x == i32::MIN;
    x += 1;
    assert -x == i32::MAX;
    assert x as i64 == -2147483647;
    check_div(-7, -2);
}
MKT
run rounding 0

for value in 'i32::MIN / -1' 'i32::MIN % -1' '1 / 0' '1 % 0' \
    'i32::MAX + 1' 'i32::MIN - 1' 'i32::MAX * 2' '-i32::MIN' \
    '2147483648u64 as i32' 'i64::MIN as i32'
do
    printf 'fn main() { let x: i32 = %s; }\n' "$value" | "$seed" > "$tmp/program.c"
    run "$value" 101
done
for claim in '1 / 0 == 1' 'u64::MAX * u64::MAX == 1'; do
    printf 'fn main() requires %s {}\n' "$claim" | "$checked" > "$tmp/program.c"
    run "$claim" 101
done
reject overflow 'fn main() { let x: i32 = 2147483648; }'
reject underflow 'fn main() { let x: i32 = -2147483649; }'
reject wrong-signed 'fn main() { let x: i32 = i64::MIN; }'
reject non-integral 'fn main() requires true + 1 == 1 {}'
reject int-argument 'fn f(n: int) {} fn main() {}'
reject int-result 'fn f() -> int { 1 } fn main() {}'
reject int-variable 'fn main() { let x: int = 1; }'
reject int-cast 'fn main() { let x: u64 = (2 as int) as u64; }'
reject int-option 'fn main() { let x: Option<int> = None; }'
printf 'Makoto divrem, signed i32 and specification integer runtime tests passed\n'
