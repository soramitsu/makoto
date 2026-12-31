#!/bin/sh
set -eu
seed=$1
checked=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-scalar-traits.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Trait dispatch failed (%s)\n' "$1" >&2; exit 1; }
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
mod check;
use check::Choice;
use check::Retain;
fn main() {
    let a = 11u64;
    let b = 4u64;
    let x = u64::choose(&a, &b);
    assert x == 11;
    let y = u64::choose(&b, &a);
    assert y == 11;
    let same = u64::hold(&x);
    assert same == x;
}
#file check
impl Marker for u64 {}
impl Retain for u64 {}
impl Choice for u64 {
    spec fn before(a: u64, b: u64) -> bool { a <= b }
    fn choose(&self, other: &u64) -> u64 {
        if self < other { other } else { self }
    }
    lemma reflexive(a: u64) {}
}
#spec check
pub trait Marker {}
pub trait Retain {
    fn hold(&self) -> Self
        ensures result == self
    { self }
}
pub trait Choice: Marker {
    spec fn before(a: Self, b: Self) -> bool;
    fn choose(&self, other: &Self) -> Self
        ensures Self::before(self, result) && Self::before(other, result)
        ensures result == self || result == other;
    lemma reflexive(a: Self)
        ensures Self::before(a, a);
}
example u64::choose(1, 7) admits 7;
example u64::choose(5, 2) forbids 2;
example u64::hold(7) admits 7;
example u64::hold(7) forbids 8;
MKT
for tool in "$seed" "$checked"; do
    build "$tool" "$work/main.mkt"
    "$work/test"
done
trap_bad 's/if self < other/if self > other/'
trap_bad 's/result == self$/result != self/'
trap_bad 's/a <= b/a > b/'
trap_bad 's/ensures result == self || result == other;/ensures result == self \&\& result == other;/'
for change in '/use check::Choice;/d' \
    '/use check::Retain;/d' \
    's/use check::Choice;/use check::Marker;/' \
    's/use check::Choice;/use wrong::Choice;/' \
    's/use check::Choice;/use check::Choice; use check::Choice;/' \
    's/choose(\&a, \&b)/choose(a, b)/' \
    's/choose(\&a, \&b)/choose(\&a, b)/' \
    's/choose(\&a, \&b)/choose(\&a, \&mut b)/' \
    's/choose(\&a, \&b)/choose(\&a, \&b, \&a)/' \
    's/choose(\&a, \&b)/choose(\&a)/' \
    's/choose(\&a, \&b)/choose(\&a, \&unknown)/' \
    's/Choice: Marker/Choice: Absent/' \
    's/impl Choice for u64/impl Choice for u32/' \
    's/impl Choice for u64/impl Absent for u64/' \
    's/impl Retain for u64 {}/impl Retain for u64 { fn extra(\&self) -> u64 { self } }/' \
    's/other: \&u64/other: \&u32/' \
    's/other: \&u64/other: \&mut u64/' \
    's/other: \&u64/second: \&u64/' \
    's/other: \&Self/other: Self/' \
    's/other: \&u64) -> u64/other: \&u64) -> u32/' \
    '/lemma reflexive(a: u64)/d' \
    's/{ self }$/{ unknown }/' \
    's/let a = 11u64;/let __mk_receiver = 1u64; let a = 11u64;/'
do
    mutate "$change"
    rc=0
    "$checked" < "$work/bad.mkt" > "$work/test.c" 2> "$work/error" || rc=$?
    [ "$rc" = 1 ] || fail "$change"
done
echo "Scalar trait dispatch passed both modes, 4 traps and 23 refusals."
