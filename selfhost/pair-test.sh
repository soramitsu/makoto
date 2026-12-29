#!/bin/sh
# Structural pairs in value position, Option arms, and proposed results.
set -eu
seed=$1
checked=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-pair.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
build() {
    "$1" < "$2" > "$work/test.c"
    "${CC:-cc}" -std=c11 -DMAKOTO_TEST -Werror=return-type "$work/test.c" -o "$work/test"
    "$work/test"
}
reject() {
    sed "$1" "$work/main" > "$work/bad"
    if cmp -s "$work/main" "$work/bad"; then echo "Missing mutation $1" >&2; exit 1; fi
    rc=0
    "$checked" < "$work/bad" > "$work/test.c" 2> "$work/err" || rc=$?
    if [ "$rc" != 1 ]; then echo "Expected refusal for $1" >&2; exit 1; fi
}
cat > "$work/main" <<'MKT'
#[derive(Copy)]
struct Value { n: u128, }
fn plus(a: u128, b: u128) -> (u128, bool)
    ensures result.1 == (a as int + b as int > u128::MAX as int)
{
    if a > u128::MAX - b { return (a - (u128::MAX - b) - 1, true); }
    (a + b, false)
}
fn item(a: u128, b: u128) -> (Value, bool) {
    let added = plus(a, b);
    (Value { n: added.0 }, added.1)
}
fn wrap(x: u128) -> Option<(Value, bool)> {
    if x == 0 { return None; }
    Some(item(x, 1))
}
fn select(x: u128) -> u128 {
    match wrap(x) {
        Some(part) => part.0.n,
        None => 0,
    }
}
fn main() {
    let a = plus(2, 3);
    assert a.0 == 5;
    assert !a.1;
    assert plus(u128::MAX, 1).0 == 0;
    let overflow = item(u128::MAX, 3);
    assert overflow.1;
    assert overflow.0.n == 2;
    assert select(8) == 9;
    assert select(0) == 0;
}
MKT
build "$seed" "$work/main"
build "$checked" "$work/main"
reject 's/a.0 == 5/a.2 == 5/'
reject 's/overflow.0.n/overflow.0.secret/'
reject 's/overflow.0.n/overflow.1.n/'
reject 's/(u128, bool)/(u128, u128)/'
reject 's/(u128, bool)/(u128::Wrong, bool)/'
reject 's/(a + b, false)/(a + b, false, true)/'
reject 's/(a + b, false)/(a + b,)/'
reject 's/(Value, bool)/(Value, Mystery)/'
reject 's/Some(item(x, 1))/Some(plus(x, 1))/'
reject 's/part.0.n/part.1/'
reject 's/assert !a.1;/a.1 = true;/'
cat > "$work/main" <<'MKT'
mod model;
fn main() {}
#file model
pub fn advance(x: u32) -> (u32, bool) { (x, true) }
pub fn checked(x: u32) -> Option<(u32, bool)> { Some(advance(x)) }
#spec model
pub fn advance(x: u32) -> (u32, bool)
    ensures result.0 == x && result.1;
example advance(4) == (4, true);
example advance(4) != (3, true);
pub fn checked(x: u32) -> Option<(u32, bool)>
    ensures match result { Some(v) => v.0 == x && v.1, None => false, };
example checked(4) == Some((4, true,));
example checked(1) != None;
MKT
build "$checked" "$work/main"
reject 's/(4, true);/(x, true);/'
reject 's/Some((4, true,))/Some((4, true, true))/'
reject 's/Some((4, true,))/Some((4, 1))/'
echo 'Pair results, projections, option arms, four examples and 14 refusals passed.'
