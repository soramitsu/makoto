#!/bin/sh
# A guarded record update preserves its source in both arms.
set -eu
test "$#" -gt 0
ulimit -c 0
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-ghost-row-choice-test.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$work/input" <<'MKT'
mod model;
use model::Row;
use model::Other;
fn inspect(ghost rows: Seq<Row>, ghost changed: bool) -> usize
    requires rows.len() == 2
    ensures result == 3
{
    proof {
        if changed { assert rows[0].entry == 11; } else { assert rows[0].entry == 7; }
        assert rows[1].entry == 8;
    }
    3
}
fn pick(i: usize, ghost rows: Seq<Row>, ghost changed: bool) -> usize {
    ghost let witness = if i < rows.len() {
        rows.update(i, Row { entry: 11 })
    } else {
        rows
    };
    proof { assert rows[0].entry == 7; }
    inspect(witness, changed)
}
fn call(data: &[Row]) -> usize {
    let first = pick(0, data@, true);
    let last = pick(9, data@, false);
    assert data[0].entry == 7;
    first + last
}
fn main() {
    let rows = [Row { entry: 7 }, Row { entry: 8 }];
    let n = call(&rows);
    assert n == 6;
}
#file model
#spec model
#[derive(Copy)]
pub struct Row { pub entry: usize }
#[derive(Copy)]
pub struct Other { pub entry: usize }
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
    for change in 's/ghost let witness/let witness/' \
        's/ghost let witness/ghost let rows/' \
        's/if i < rows.len()/if i/' \
        's/rows.update(i,/rows.update(true,/' \
        's/rows.update(i, Row/rows.update(i, Other/' \
        's/entry: 11/entry: true/' \
        's/entry: 11/unknown: 11/' \
        's/^        rows$/        missing/' \
        's/^        rows$/        rows@/' \
        's/^        rows$/        rows.update(0, Row { entry: 7 })/' \
        's/inspect(witness, changed)/inspect(witness@, changed)/' \
        's/inspect(witness, changed)/witness.len()/' \
        's/inspect(witness, changed)/witness[0].entry/' \
        's/inspect(witness, changed)/let hidden = witness; 3/' \
        's/inspect(witness, changed)/witness[0] = Row { entry: 0 }; 3/' \
        's/^fn inspect(ghost rows: Seq<Row>/fn inspect(ghost rows: Seq<Other>/' \
        's/rows.update(i,/rows.update(i, missing(),/' \
        's/rows.update(i,/unknown.update(i,/'; do
        edit "$change"
        rc=0
        "$tool" < "$work/bad" > "$work/output.c" 2>"$work/log" || rc=$?
        if [ "$rc" != 1 ] || ! grep -q '^#error Makoto translation failed' "$work/output.c"; then
            echo "Expected rejection for $change ($rc)" >&2
            exit 1
        fi
    done
    for change in 's/if i < rows.len()/if 0 < rows.len()/' \
        's/entry: 11/entry: 12/' \
        's/pick(9, data@, false)/pick(9, data@, true)/' \
        's/ensures result == 3/ensures result != 3/'; do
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
echo 'ghost-row-choice-test passed with 18 refusals and 4 traps.'
