#!/bin/sh
set -eu
seed=$1
checked=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-private-lemma.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Private lemma check failed (%s)\n' "$1" >&2; exit 1; }
build() {
    "$1" < "$2" > "$work/test.c" || fail "$2"
    cc -std=c11 -Werror=return-type -O1 "$work/test.c" -o "$work/test"
}
mutate() {
    sed "$1" "$work/main.mkt" > "$work/bad.mkt"
    if cmp -s "$work/main.mkt" "$work/bad.mkt"; then fail "$1 absent"; fi
}
reject() {
    mutate "$1"
    rc=0
    "$checked" < "$work/bad.mkt" > "$work/bad.c" 2> "$work/err" || rc=$?
    [ "$rc" -eq 1 ] || fail "$1"
}
cat > "$work/main.mkt" <<'MKT'
mod range;
mod check;
fn main() { assert check::value(4) == 4; }
#file range
pub fn id(n: u8) -> u8 { n }
#file check
use range::nonneg;
lemma descend(n: int)
    requires nonneg(n)
    ensures n >= 0
    decreases n
{
    if n > 0 { descend(n - 1); }
    assert nonneg(n);
}
fn stage(n: u8) -> u8 ensures within(n as int) { n }
pub fn value(n: u8) -> u8 {
    proof { descend(n as int); prefix(n as int); assert hidden(n as int); }
    stage(n)
}
#spec range
pub spec fn nonneg(n: int) -> bool { n >= 0 }
pub fn id(n: u8) -> u8 ensures result == n;
#proof range
pub lemma lower(n: int)
    requires nonneg(n)
    ensures n >= 0
{ assert n >= 0; }
#spec check
pub fn value(n: u8) -> u8 ensures result == n && nonneg(n as int);
#proof check
use range::lower;
pub spec fn within(n: int) -> bool { n >= 0 }
spec fn hidden(n: int) -> bool { n >= 0 }
lemma prefix(n: int)
    requires n >= 0
    ensures n >= 0
{
    lower(n);
    assert hidden(n);
    descend(n);
}
MKT
trap_case() {
    mutate "$1"
    build "$tool" "$work/bad.mkt"
    code=0
    "$work/test" </dev/null > "$work/log" 2>&1 || code=$?
    [ "$code" = 101 ] || fail "$1 status $code"
    grep -q 'Makoto runtime check failed' "$work/log"
}
for tool in "$seed" "$checked"; do
    build "$tool" "$work/main.mkt"
    "$work/test"
    trap_case 's/descend(n - 1)/descend(n)/'
    trap_case 's/assert nonneg(n)/assert n < 4/'
    trap_case 's/lower(n);/lower(0 - 1);/'
    trap_case 's/within(n: int) -> bool { n >= 0 }/within(n: int) -> bool { n < 4 }/'
    trap_case 's/ensures n >= 0/ensures n < 4/'
done
reject 's/pub lemma lower/lemma lower/'
reject 's/pub spec fn nonneg/spec fn nonneg/'
reject 's/use range::lower;/use range::lower; use range::lower;/'
reject 's/use range::lower;/use range::lower; use range::missing;/'
reject 's/use range::lower;/use range::lower; use range::id;/'
reject 's/use range::lower;/use range::lower; use range::nonneg;/'
reject 's/use range::lower;/use check::lower;/'
reject 's/use range::lower;//'
reject 's/use range::nonneg;//'
reject 's/lemma descend/pub lemma descend/'
reject 's/lemma descend/lemma descend(n: int) ensures true {} lemma descend/'
reject 's/lemma descend/lemma nonneg(n: int) ensures true {} lemma descend/'
reject 's/lemma descend/lemma value(n: int) ensures true {} lemma descend/'
reject 's/lemma prefix/lemma descend(n: int) ensures true {} lemma prefix/'
reject 's/    decreases n//'
reject 's/descend(n - 1)/prefix(n - 1)/'
reject 's/descend(n - 1)/descend(true)/'
reject 's/    lower(n);/    lower(false);/'
reject 's/descend(n as int);/lower(n as int);/'
reject 's/pub fn value(n: u8) -> u8 {/pub fn value(n: u8) -> u8 { descend(n as int);/'
reject 's/ensures result == n \&\& nonneg/ensures result == n \&\& hidden/'
reject 's/pub spec fn within/spec fn within/'
reject 's/ensures result == n \&\& nonneg/ensures result == n \&\& within/'
reject 's/pub fn value(n: u8) -> u8 {/pub fn value(n: u8) -> u8 requires within(n as int) {/'
reject 's/pub fn id(n: u8) -> u8 { n }/pub fn id(n: u8) -> u8 { proof { assert within(n as int); } n }/'
reject 's/use range::lower;/use range::lower; use range::within;/'
reject 's/spec fn hidden/spec fn lower(n: int) -> bool {true} spec fn hidden/'
reject 's/pub fn id(n: u8) -> u8 { n }/pub fn id(n: u8) -> u8 { proof { assert hidden(n as int); } n }/'
reject 's/pub fn value(n: u8) -> u8 {/pub fn value(n: u8) -> u8 requires hidden(n as int) {/'
printf 'Private recursive lemmas, proof imports, model visibility, five runtime traps and 29 refusals passed.\n'
