#!/bin/sh
# Empty ghost sequences take their record type from the callee.
set -eu
test "$#" -gt 0
ulimit -c 0
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-ghost-empty-test.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$work/input" <<'MKT'
mod state;
use state::Model;
use state::Band;
use state::Visit;
spec fn none() -> Model {
    Model { entry: 0 }
}
fn relay(ghost v: Seq<Visit>, ghost b: Seq<Band>) -> usize {
    state::count(3, v, b, none())
}
fn length(v: &[Visit]) -> usize { v.len() }
fn main() {
    let a = state::count(4, [], [], none());
    let b = relay([ /* empty */ ], []);
    assert a == 4 && b == 3;
}
#file state
pub fn count(n: usize, ghost v: Seq<Visit>, ghost b: Seq<Band>, ghost m: Model) -> usize {
    proof {
        assert m.entry == 0;
        assert v.len() == 0;
        assert b.len() == 0;
        assert v == v && b == b;
    }
    n
}
#spec state
#[derive(Copy)]
pub struct Band { pub lo: i64, pub hi: i64 }
#[derive(Copy)]
pub struct Visit { pub delay: usize, pub saved: Band }
#[derive(Copy)]
pub struct Model { pub entry: usize }
pub fn count(n: usize, ghost v: Seq<Visit>, ghost b: Seq<Band>, ghost m: Model) -> usize
    requires v.len() == 0 && b.len() == 0
    ensures result == n;
MKT
build() {
    "$tool" < "$1" > "$work/code.c"
    set -- -std=c11 -O0 -Werror=return-type -Werror=incompatible-pointer-types
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" "$work/code.c" -o "$work/app"
}
edit() {
    sed "$1" "$work/input" > "$work/bad"
    if cmp -s "$work/input" "$work/bad"; then echo "Edit missing $1" >&2; exit 1; fi
}
for tool do
    build "$work/input"
    "$work/app"
    for change in 's/count(4, \[\]/count(4, [1]/' \
        's/count(4, \[\]/count(4, [,]/' \
        's/count(4, \[\]/count(4, [[]]/' \
        's/count(4, \[\]/count(4, [1; 0]/' \
        's/count(4, \[\]/count(4, []@/' \
        's/count(4, \[\]/count(4, [].len()/' \
        's/count(4, \[\]/count(4, [] + []/' \
        's/count(4, \[\]/count(4, [] unknown/' \
        's/count(4, \[\]/count(4, []::value/' \
        's/count(4, \[\]/count(4,/' \
        's/count(4, \[\], \[\], none()/count(4, [], [], []/' \
        's/count(4, \[\]/count([], []/' \
        's/state::count(4, \[\], \[\], none())/length([])/' \
        's/count(3, v, b,/count(3, b, v,/' \
        's/^    n$/    v.len()/'; do
        edit "$change"
        rc=0
        "$tool" < "$work/bad" > "$work/output.c" 2>"$work/log" || rc=$?
        if [ "$rc" != 1 ] || ! grep -q '^#error Makoto translation failed' "$work/output.c"; then
            echo "Expected rejection for $change ($rc)" >&2
            exit 1
        fi
    done
    for change in 's/assert v.len() == 0;/assert v.len() != 0;/' \
        's/assert b.len() == 0;/assert b.len() != 0;/' \
        's/assert m.entry == 0;/assert m.entry == 1;/' \
        's/assert v == v/assert v != v/' \
        's/assert v.len() == 0;/assert v[0].delay == 0;/'; do
        edit "$change"
        build "$work/bad"
        rc=0
        "$work/app" > "$work/log" 2>&1 || rc=$?
        if [ "$rc" != 101 ] || ! grep -q 'Makoto runtime check failed' "$work/log"; then
            echo "Expected trap for $change ($rc)" >&2
            exit 1
        fi
    done
done
echo 'ghost-empty-test passed with 15 refusals and 5 traps.'
