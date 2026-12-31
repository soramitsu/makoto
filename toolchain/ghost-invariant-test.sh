#!/bin/sh
# A ghost predicate result cannot drive an executable branch.
set -eu
test "$#" -gt 0
ulimit -c 0
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-ghost-invariant.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$work/input" <<'MKT'
mod rows;
use rows::Model;
use rows::Row;
spec fn named() -> Model {
    Model { entry: 7 }
}
fn call(data: &[Row]) -> usize {
    rows::inspect(data@, named())
}
fn main() {
    let rows = [Row { value: 7 }, Row { value: 8 }];
    let n = call(&rows);
    assert n == 2;
}
#file rows
fn ordinary(m: Model) -> bool {
    m.entry == 7
}
spec fn allowed(m: Model) -> bool {
    m.entry == 7
}
pub fn inspect(ghost refs: Seq<Row>, ghost m: Model) -> usize {
    ghost let live = allowed(m);
    proof { assert live; }
    let mut i = 0usize;
    while i < 2
        invariant i <= 2
        invariant live && m.entry == 7
        invariant refs.len() == 2
        decreases 2 - i
    {
        i = i + 1;
    }
    i
}
#spec rows
#[derive(Copy)]
pub struct Row { pub value: usize }
#[derive(Copy)]
pub struct Model { pub entry: usize }
pub fn inspect(ghost refs: Seq<Row>, ghost m: Model) -> usize
    requires refs.len() == 2
    ensures result == 2;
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
    for change in 's/ghost let live/let live/' 's/ghost let live/ghost let m/' \
        's/allowed(m);/allowed(m) || true;/' 's/allowed(m);/allowed(m.entry);/' \
        's/allowed(m);/allowed(m, true);/' 's/allowed(m);/missing(m);/' 's/allowed(m);/ordinary(m);/' \
        's/^    i$/    if live { return 0; } i/' 's/^    i$/    let copy = live; if copy { return 0; } i/' \
        's/while i < 2/while live/' 's/while i < 2/while i < refs.len()/' \
        's/while i < 2/while i < m.entry/' 's/^    i$/    refs.len()/' \
        's/i = i + 1;/i = m.entry;/' 's/i = i + 1;/i = refs.len();/' \
        's/i = i + 1;/if live { i = i + 1; } else { return 0; }/' \
        's/invariant live \&\& m.entry == 7/invariant m.entry/'; do
        edit "$change"
        rc=0
        "$tool" < "$work/bad" > "$work/output.c" 2>"$work/log" || rc=$?
        if [ "$rc" != 1 ] || ! grep -q '^#error Makoto translation failed' "$work/output.c"; then
            echo "Expected rejection for $change ($rc)" >&2
            exit 1
        fi
    done
    for change in 's/Model { entry: 7 }/Model { entry: 8 }/' 's/assert live/assert !live/' \
        's/invariant live \&\& m.entry == 7/invariant live \&\& m.entry == 8/' \
        's/invariant refs.len() == 2/invariant refs.len() == 1/'; do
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
echo 'Ghost predicates and loop invariants passed with 17 refusals and four traps.'
