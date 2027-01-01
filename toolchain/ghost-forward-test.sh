#!/bin/sh
# A complete ghost argument can be forwarded to a matching ghost formal.
set -eu
test "$#" -gt 0
ulimit -c 0
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-ghost-forward.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$work/input" <<'MKT'
mod sink;
use sink::Row;
use sink::Model;
spec fn named() -> Model {
    Model { entry: 7 }
}
fn choose(a: usize, b: usize) -> usize {
    a + b
}
fn relay(ghost refs: Seq<Row>, ghost active: bool, ghost m: Model) -> usize
    ensures result == 3
{
    sink::inspect(choose(1, 2), refs, active, m)
}
fn call(data: &[Row]) -> usize {
    relay(data@, true, named())
}
fn main() {
    let rows = [Row { value: 7 }, Row { value: 8 }];
    let n = call(&rows);
    assert n == 3;
}
#file sink
pub fn visible(flag: bool) -> bool { flag }
pub fn inspect(n: usize, ghost refs: Seq<Row>, ghost active: bool, ghost m: Model) -> usize {
    proof {
        assert active;
        assert m.entry == 7;
        assert refs.len() == 2;
    }
    n
}
#spec sink
#[derive(Copy)]
pub struct Row { pub value: usize }
#[derive(Copy)]
pub struct Model { pub entry: usize }
pub fn inspect(n: usize, ghost refs: Seq<Row>, ghost active: bool, ghost m: Model) -> usize
    requires n == 3 && refs.len() == 2 && active && m.entry == 7
    ensures result == n;
pub fn visible(flag: bool) -> bool
    ensures result == flag;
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
    for change in 's/relay(data@/relay(data/' 's/relay(data@/relay(data@@/' \
        's/), refs, active, m)/), refs@, active, m)/' 's/), refs, active, m)/), refs, !active, m)/' \
        's/), refs, active, m)/), refs, active, active)/' 's/), refs, active, m)/), refs, sink::visible(active), m)/' \
        's/^    sink::inspect/    if sink::visible(active) { return 2; } sink::inspect/' \
        's/^    sink::inspect/    let leaked = m.entry; sink::inspect/' \
        's/^    sink::inspect/    let leaked = refs.len(); sink::inspect/' \
        's/^    sink::inspect/    if active { return 2; } sink::inspect/' \
        's/^    sink::inspect/    let got = sink::inspect/;s/, refs, active, m)$/, refs, active, m); if active { return 2; } got/' \
        's/choose(1, 2)/choose(m.entry, 2)/' 's/choose(1, 2)/choose(1, refs.len())/' \
        's/^    n$/    m.entry/' 's/^    n$/    if active { return 1; } n/' 's/^    n$/    refs.len()/'; do
        edit "$change"
        rc=0
        "$tool" < "$work/bad" > "$work/output.c" 2>"$work/log" || rc=$?
        if [ "$rc" != 1 ] || ! grep -q '^#error Makoto translation failed' "$work/output.c"; then
            echo "Expected rejection for $change ($rc)" >&2
            exit 1
        fi
    done
    # Ordinary compilation enforces inline postconditions. The checked
    # build additionally enforces the companion postcondition of inspect.
    promise='s/ensures result == 3/ensures result != 3/'
    if [ "${CHECKED:-0}" = 1 ]; then promise='s/ensures result == n/ensures result != n/'; fi
    for change in 's/relay(data@, true/relay(data@, false/' 's/entry: 7/entry: 8/' \
        's/assert refs.len() == 2/assert refs.len() == 1/' "$promise"; do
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
echo 'Qualified ghost forwarding passed with 16 refusals and four traps.'
