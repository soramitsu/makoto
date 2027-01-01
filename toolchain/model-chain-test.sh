#!/bin/sh
# Implementation models, imported model chains, lemma branches and
# closed examples from the chrono closure.
set -eu
seed=${1:?supply the regular compiler}
checked=${2:?supply the checked compiler}
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-model-chain.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM

cat > "$work/good" <<'MKT'
mod numbers;
mod bounds;
fn main() {
    assert numbers::within(-1439);
    assert !numbers::within(-1440);
    assert numbers::within(0);
}
#file numbers
spec fn local(n: int) -> bool { allowed(n) }
fn test_bound(n: i32) -> bool
    ensures result == local(n as int)
{
    proof { nested(n as int); }
    -1439 <= n && n <= 1439
}
pub fn within(n: i32) -> bool { test_bound(n) }
#file bounds
pub fn identity(x: u8) -> u8 { x }
#spec numbers
use bounds::allowed;
pub fn within(n: i32) -> bool
    ensures result == allowed(n as int);
example within(-1439) == true;
example within(-1440) != true;
#proof numbers
lemma base(n: int)
    ensures n == n
{
    assert n == n;
}
lemma nested(n: int)
    ensures n == n
{
    base(n);
    if n < 0 {
        if n == -1439 { assert n < 0; } else { assert n != -1439; }
    } else if n == 0 {
        assert n == 0;
    }
    if n > 0 { assert n >= 1; }
    assert n == n;
}
#spec bounds
pub spec fn allowed(n: int) -> bool { lower(n) && n <= 1439 }
spec fn lower(n: int) -> bool { pass(n) }
spec fn pass(n: int) -> bool { -1439 <= n }
pub fn identity(x: u8) -> u8 ensures result == x;
MKT

cat > "$work/cases" <<'MKT'
mod examples;
fn main() {}
#file examples
pub fn wrap(n: i64) -> Option<i64> { Some(n) }
pub fn record(n: i64) -> Option<Item> { Some(Item { number: n }) }
pub fn keep(k: u8, bytes: &mut [u8]) -> usize { bytes.len() }
#spec examples
#[derive(Copy)]
pub struct Item { pub number:i64 }
pub fn wrap(n:i64) -> Option<i64> ensures result == Some(n);
pub fn record(n:i64) -> Option<Item>
    ensures match result { Some(r) => r.number == n, None => false };
pub fn keep(k:u8, bytes:&mut [u8]) -> usize
    ensures result == bytes.len() && bytes == old(bytes);
example wrap(-4) == Some(-4);
example wrap(-4) != Some(-5);
example record(-4) == Some(Item { number: -4 });
example record(-4) != None;
example keep(0, b"A\x00B" => b"A\x00B") == 3;
example keep(0, b"A\x00B" => b"A\x00C") != 3;
MKT

refuse() {
    sed "$2" "$work/$1" > "$work/change"
    if cmp -s "$work/$1" "$work/change"; then echo "No change for $2" >&2; exit 1; fi
    rc=0
    "$compiler" < "$work/change" > "$work/bad.c" 2> "$work/err" || rc=$?
    if [ "$rc" != 1 ]; then echo "Unexpected status $rc for $2" >&2; exit 1; fi
}

run() {
    "$compiler" < "$1" > "$work/program.c"
    "${CC:-cc}" -std=c11 -Werror=return-type ${3+"$3"} "$work/program.c" -o "$work/program"
    rc=0
    "$work/program" </dev/null > "$work/out" 2> "$work/log" || rc=$?
    if [ "$rc" != "$2" ]; then echo "Expected $2, got $rc for $1" >&2; exit 1; fi
    if [ "$rc" = 101 ]; then grep -q 'Makoto runtime check failed' "$work/log"; fi
}

for compiler in "$seed" "$checked"; do
    run "$work/good" 0
    run "$work/good" 0 -DMAKOTO_TEST
    refuse good 's/{ -1439 <= n }/{ lower(n) }/'
    refuse good 's/{ -1439 <= n }/{ allowed(n) }/'
    refuse good 's/{ -1439 <= n }/{ pass(n) }/'
    refuse good 's/#spec bounds/#spec bounds use numbers::local;/'
    refuse good 's/spec fn local/pub spec fn local/'
    refuse good 's/spec fn local/fn local(n:int)->bool { true } spec fn local/'
    refuse good 's/spec fn local/spec fn local(n:int)->bool { true } spec fn local/'
    refuse good 's/    base(n);/    nested(n);/'
    refuse good 's/    base(n);/    missing(n);/'
    refuse good 's/if n == -1439/if 12/'
    refuse good 's/-1439 <= n \&\& n <=/-2147483649 <= n \&\& n <=/'
    refuse good 's/-1439 <= n \&\& n <=/-1439i64 <= n \&\& n <=/'
    sed 's/assert n != -1439;/assert n == -1439;/' "$work/good" > "$work/change"
    run "$work/change" 101
done
compiler=$checked
run "$work/cases" 0 -DMAKOTO_TEST
[ "$(grep -c 'm_bool admitted=' "$work/program.c")" -eq 6 ]
refuse cases 's/Some(-5)/Some(n)/'
refuse cases 's/Some(-5)/Some(-9223372036854775809)/'
refuse cases 's/Item { number: -4 }/Item { number: n }/'
refuse cases 's/=> b"A\\x00B"/=> b"AB"/'
for edit in 's/Some(-5)/Some(-4)/' 's/number: -4/number: 3/' 's/=> b"A\\x00C"/=> b"A\\x00B"/'; do
    sed "$edit" "$work/cases" > "$work/change"
    run "$work/change" 101 -DMAKOTO_TEST
done
echo 'Private models, acyclic calls, nested lemmas and six option and byte transitions passed.'
