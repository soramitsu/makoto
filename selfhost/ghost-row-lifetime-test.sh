#!/bin/sh
# Snapshot copies survive the creating expression, then end with their scope.
set -eu
test "$#" -gt 0
ulimit -c 0
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-ghost-row-lifetime-test.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$work/input" <<'MKT'
mod model;
use model::Row;
fn inspect(ghost rows: Seq<Row>, ghost changed: bool) -> usize {
    proof {
        if rows.len() > 0 {
            assert rows[0].entry == 7;
            if changed { assert rows[0].delay == 11; } else { assert rows[0].delay == 3; }
        }
    }
    3
}
fn pick(i: usize, ghost rows: Seq<Row>, ghost changed: bool) -> usize {
    let mut k = 0usize;
    while k < 2
        invariant k <= 2
        decreases 2 - k
    {
        ghost let witness = if i < rows.len() {
            rows.update(i, Row { entry: rows[i].entry, delay: 11 })
        } else {
            rows
        };
        let answer = inspect(witness, changed);
        if i == 0 { return answer; }
        k = k + 1;
    }
    3
}
fn call(data: &[Row]) -> usize {
    let first = pick(0, data@, true);
    let last = pick(9, data@, false);
    first + last
}
fn main() {
    let rows = [Row { entry: 7, delay: 3 }, Row { entry: 8, delay: 5 }];
    let n = call(&rows);
    assert n == 6 && rows[0].delay == 3;
    let empty = call(&rows[0..0]);
    assert empty == 6;
}
#file model
#spec model
#[derive(Copy)]
pub struct Row { pub entry: usize, pub delay: usize }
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
    for change in 's/^    3$/    witness.len()/' \
        's/entry: rows\[i\].entry/entry: rows[i].missing/' \
        's/inspect(witness, changed)/inspect(witness@, changed)/'; do
        edit "$change"
        rc=0
        "$tool" < "$work/bad" > "$work/output.c" 2>"$work/log" || rc=$?
        if [ "$rc" != 1 ] || ! grep -q '^#error Makoto translation failed' "$work/output.c"; then
            echo "Expected rejection for $change ($rc)" >&2
            exit 1
        fi
    done
    for change in 's/entry: rows\[i\].entry/entry: rows[i + 2].entry/' \
        's/rows\[0\].delay == 11/rows[0].delay == 10/'; do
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
echo 'ghost-row-lifetime-test passed with 3 refusals and 2 traps.'
