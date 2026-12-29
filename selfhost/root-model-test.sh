#!/bin/sh
# Private root models return ordinary inline records to proof expressions.
set -eu
test "$#" -gt 0
ulimit -c 0
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-root-model.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Root record model check failed (%s)\n' "$1" >&2; exit 1; }
cat > "$tmp/local" <<'MKT'
#[derive(Copy)]
struct Model { status: u8, states: usize, entry: usize, tried: usize }
spec fn none() -> Model {
    Model { status: 0, states: 0, entry: 0, tried: 0 }
}
spec fn named(x: usize) -> Model
    requires x < 8
{
    Model { status: 1, states: 2, entry: x, tried: 3 }
}
fn check(x: usize) -> usize
    requires x < 8
    ensures result == named(x).entry
{
    proof {
        assert none().entry == 0;
        assert named(x).tried == 3;
    }
    x
}
fn main() {
    let value = check(7);
    assert value == 7;
}
MKT
cat > "$tmp/module" <<'MKT'
mod wander;
use wander::Model;
spec fn none() -> Model {
    Model { status: 0, states: 0, entry: 0, tried: 0 }
}
fn main() {
    proof { assert none().entry == 0; }
    let value = wander::check();
    assert value == 1;
}
#file wander
spec fn none() -> Model {
    Model { status: 0, states: 0, entry: 12, tried: 0 }
}
pub fn check() -> usize {
    proof { assert none().entry == 12; }
    1
}
#spec wander
#[derive(Copy)]
pub struct Model { pub status: u8, pub states: usize, pub entry: usize, pub tried: usize }
pub fn check() -> usize ensures result == 1;
MKT
run_case() {
    "$compiler" < "$1" > "$tmp/test.c" || fail "translate $1"
    expected=$2
    set -- -std=c11 -O0 -Werror=return-type -Werror=incompatible-pointer-types "$tmp/test.c" -o "$tmp/test"
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@"
    rc=0
    "$tmp/test" > "$tmp/out" 2> "$tmp/err" || rc=$?
    test "$rc" = "$expected" || fail "runtime $rc instead of $expected"
    test ! -s "$tmp/out" || fail "unexpected output"
}
refuse() {
    sed "$1" "$tmp/local" > "$tmp/mutant"
    if cmp -s "$tmp/local" "$tmp/mutant"; then fail "unapplied edit $1"; fi
    reject_mutant "$1"
}
reject_mutant() {
    rc=0
    "$compiler" < "$tmp/mutant" > "$tmp/bad.c" 2> "$tmp/error" || rc=$?
    test "$rc" = 1 || fail "accepted $1"
    test ! -s "$tmp/bad.c" || grep -q '^#error Makoto translation failed' "$tmp/bad.c" || fail "partial C $1"
}
for compiler in "$@"; do
    run_case "$tmp/local" 0
    run_case "$tmp/module" 0
    sed 's/none().entry == 0/none().entry == 1/' "$tmp/local" > "$tmp/false"
    run_case "$tmp/false" 101
    sed 's/named(x).tried/named(8).tried/' "$tmp/local" > "$tmp/violated"
    run_case "$tmp/violated" 101
    refuse '/^#\[derive/d'
    refuse 's/^spec fn none/pub spec fn none/'
    refuse 's/entry: 0/entry: true/'
    refuse 's/entry: 0, //'
    refuse 's/spec fn none() -> Model/spec fn none() -> Model uses io/'
    refuse 's/^fn main()/fn none() -> usize { 1 } fn main()/'
    refuse 's/spec fn named(x: usize)/spec fn none(x: usize)/'
    refuse 's/let value = check(7);/let value = none().entry;/'
    refuse 's/let value = check(7);/let leaked = none(); let value = leaked.entry;/'
    refuse 's/let value = check(7);/let value = check(none().entry);/'
    refuse 's/^fn main()/spec fn unused() -> Model { false } fn main()/'
    refuse 's/^fn main()/spec fn cycle() -> Model { cycle() } fn main()/'
    refuse 's/^fn main()/spec fn unused(x: Vec<u8>) -> Model { none() } fn main()/'
    # A same-named private model in the root is invisible in wander.
    sed '/^#file wander$/,/^pub fn check()/ { /^spec fn none()/,/^}/d; }' "$tmp/module" > "$tmp/mutant"
    reject_mutant 'cross-module model lookup'
    # A local binding and a model cannot claim the same declaration name.
    sed 's/^fn main()/const none: usize = 1; fn main()/' "$tmp/local" > "$tmp/mutant"
    reject_mutant 'conflicting constant'
done
echo 'Private root record models passed projection, owner isolation, contract and storage controls.'
