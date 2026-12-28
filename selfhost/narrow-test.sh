#!/bin/sh
set -eu
seed=$1
checked=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-narrow.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Small signed integers check failed (%s)\n' "$1" >&2; exit 1; }
build() {
    "$1" < "$2" > "$work/test.c" || fail "$2"
    set -- -std=c11 -Werror=return-type -O1
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" "$work/test.c" -o "$work/test"
}
mutate() {
    sed "$1" "$work/main.mkt" > "$work/bad.mkt"
    if cmp -s "$work/main.mkt" "$work/bad.mkt"; then fail "$1 absent"; fi
}
trap_bad() {
    mutate "$1"
    build "$checked" "$work/bad.mkt"
    rc=0
    "$work/test" > "$work/out" 2> "$work/err" || rc=$?
    [ "$rc" -eq 101 ] || fail "$1"
}
cat > "$work/main.mkt" <<'MKT'
mod limits;
fn main() {
    let a: i8 = limits::code(-128);
    let b: i16 = limits::distance(32767, 12);
    assert a == i8::MIN;
    assert b == 32755;
    assert limits::code(127) == i8::MAX;
    assert limits::distance(-32768, 0) == i16::MIN;
    assert limits::flip(2) == -2;
    assert limits::sum(120, 7) == 127;
    assert limits::product(-14, 9) == -126;
    assert limits::quotient(-15, 3) == -5;
    assert limits::leftover(-15, 4) == -3;
    let n: i16 = -32768i16;
    let m: i8 = 124i8;
    assert n as i64 == -32768 && m as i64 == 124;
}
#file limits
pub fn code(a: i8) -> i8 { a }
pub fn distance(a: i16, b: i16) -> i16 { a - b }
pub fn flip(x: i8) -> i8 { -x }
pub fn sum(a: i8, b: i8) -> i8 { a + b }
pub fn product(a: i8, b: i8) -> i8 { a * b }
pub fn quotient(a: i16, b: i16) -> i16 { a / b }
pub fn leftover(a: i16, b: i16) -> i16 { a % b }
#spec limits
pub fn code(a: i8) -> i8 ensures result == a;
pub fn distance(a: i16, b: i16) -> i16 ensures result as int == a as int - b as int;
example code(-128) == -128;
example code(127) != 126;
example distance(2, 3) == -1;
MKT
for tool in "$seed" "$checked"; do
    build "$tool" "$work/main.mkt"
    "$work/test"
    if [ "$tool" = "$checked" ]; then
        [ "$(grep -c '^m_bool admitted=1;' "$work/test.c")" = 3 ] || fail examples
        "${CC:-cc}" -std=c11 -DMAKOTO_TEST "$work/test.c" -o "$work/examples"
        "$work/examples"
    fi
    for edit in 's/code(-128)/code(-129)/' 's/code(127)/code(128)/' \
        's/distance(32767/distance(32768/' 's/distance(-32768/distance(-32769/' \
        's/124i8/128i8/' 's/-32768i16/-32769i16/' 's/124i8/124i16/' \
        's/let m: i8/let m: u8/' 's/sum(120, 7)/sum(120, true)/'
    do
        mutate "$edit"
        rc=0
        "$tool" < "$work/bad.mkt" > "$work/bad.c" 2> "$work/err" || rc=$?
        [ "$rc" -eq 1 ] || fail "$edit"
    done
done
trap_bad 's/ensures result == a/ensures result != a/'
for expr in 'sum(127, 1)' 'sum(-128, -1)' 'flip(-128)' 'product(-65, 2)' \
            'distance(-32768, 1)' 'quotient(-32768, -1)' 'leftover(-32768, -1)' \
            'quotient(5, 0)' 'leftover(1, 0)'
do
    # Force evaluation before any client assertion could report a trap.
    mutate "s/fn main() {/fn main() { let bad = limits::$expr;/"
    for tool in "$seed" "$checked"; do
        build "$tool" "$work/bad.mkt"
        rc=0
        "$work/test" > "$work/out" 2> "$work/err" || rc=$?
        [ "$rc" -eq 101 ] || fail "$expr"
    done
done
echo 'Signed byte and halfword checks passed both modes, 10 traps and nine refusals.'
