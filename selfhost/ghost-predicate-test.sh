#!/bin/sh
# Only qualified model predicates may supply a proof-only boolean binding.
set -eu
test "$#" -gt 0
ulimit -c 0
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-ghost-predicate-test.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$work/input" <<'MKT'
mod model;
use model::Row;
use model::Model;
fn ordinary() -> bool { true }
fn inspect(k: usize, ghost refs: Seq<Row>, ghost m: Model) -> usize {
    ghost let rival = model::valid(refs, m) && m.entry <= k;
    ghost let saved = model::valid(refs, m);
    ghost let either = model::valid(refs, m) || m.entry > k;
    proof {
        assert rival;
        assert saved;
        assert either;
    }
    let mut i = 0usize;
    while i < 2
        invariant i <= 2
        invariant rival && saved && either
        decreases 2 - i
    {
        i = i + 1;
    }
    i
}
fn relay(data: &[Row]) -> usize {
    inspect(7, data@, Model { entry: 7 })
}
fn main() {
    let rows = [Row { value: 7 }, Row { value: 8 }];
    let n = relay(&rows);
    assert n == 2;
}
#file model
pub fn seen() -> bool { true }
#spec model
#[derive(Copy)]
pub struct Row { pub value: usize }
#[derive(Copy)]
pub struct Model { pub entry: usize }
pub spec fn valid(rows: Seq<Row>, m: Model) -> bool {
    rows.len() == 2 && rows[0].value == m.entry
}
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
    for change in 's/ghost let rival/let rival/' \
        's/ghost let rival/ghost let m/' \
        's/ghost let rival/ghost let refs/' \
        's/model::valid(refs, m);/model::missing(refs, m);/' \
        's/model::valid(refs, m);/bad::valid(refs, m);/' \
        's/model::valid(refs, m);/model::valid(refs, m.entry);/' \
        's/model::valid(refs, m);/model::valid(refs);/' \
        's/model::valid(refs, m);/model::valid(refs, m, m);/' \
        's/model::valid(refs, m);/model::seen();/' \
        's/model::valid(refs, m);/model::valid(refs, m) == true;/' \
        's/pub spec fn valid/spec fn valid/' \
        's/m.entry <= k;/m.entry;/' \
        's/m.entry <= k;/ordinary();/' \
        's/m.entry <= k;/missing;/' \
        's/m.entry <= k;/;/' \
        's/m.entry > k;/model::seen();/' \
        's/while i < 2/while rival/' \
        's/i = i + 1;/if rival { return 0; } i = i + 1;/' \
        's/^    i$/    let copy = saved; if copy { return 0; } i/' \
        's/^    i$/    if either { return 0; } i/'; do
        edit "$change"
        rc=0
        "$tool" < "$work/bad" > "$work/output.c" 2>"$work/log" || rc=$?
        if [ "$rc" != 1 ] || ! grep -q '^#error Makoto translation failed' "$work/output.c"; then
            echo "Expected rejection for $change ($rc)" >&2
            exit 1
        fi
    done
    for change in 's/inspect(7,/inspect(6,/' \
        's/Row { value: 7 }/Row { value: 8 }/' \
        's/assert saved;/assert !saved;/' \
        's/assert either;/assert !either;/'; do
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
echo 'ghost-predicate-test passed with 20 refusals and 4 traps.'
