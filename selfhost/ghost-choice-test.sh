#!/bin/sh
# Proof integers evaluate the chosen branch and keep their mathematical value.
set -eu
test "$#" -gt 0
ulimit -c 0
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-ghost-choice-test.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$work/input" <<'MKT'
mod model;
use model::Row;
fn accept(ghost k: int) -> usize
    requires k == 7 || k == -1
    ensures result == 3
{
    proof { assert k == 7 || k == -1; }
    3
}
fn read(i: usize, ghost refs: Seq<Row>, ghost live: bool) -> usize {
    ghost let value = if live { refs[i].entry as int } else { -1 };
    proof {
        if live { assert value == 7; } else { assert value == -1; }
    }
    accept(value)
}
fn call(data: &[Row]) -> usize {
    let first = read(0, data@, true);
    let last = read(9, data@, false);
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
    for change in 's/ghost let value/let value/' \
        's/ghost let value/ghost let live/' \
        's/if live { refs/if i { refs/' \
        's/if live { refs/if missing { refs/' \
        's/else { -1 }/else { true }/' \
        's/else { -1 }/else { missing }/' \
        's/else { -1 }/else { 0; 1 }/' \
        's/refs\[i\].entry as int/true/' \
        's/refs\[i\].entry as int/refs[i].missing as int/' \
        's/\[i\].entry/[true].entry/' \
        's/^    accept(value)$/    value as usize/' \
        's/^    accept(value)$/    if value == 7 { return 1; } 3/' \
        's/^    accept(value)$/    let alias = value; 3/' \
        's/^    accept(value)$/    refs.len()/' \
        's/accept(value)/accept(value + 1)/'; do
        edit "$change"
        rc=0
        "$tool" < "$work/bad" > "$work/output.c" 2>"$work/log" || rc=$?
        if [ "$rc" != 1 ] || ! grep -q '^#error Makoto translation failed' "$work/output.c"; then
            echo "Expected rejection for $change ($rc)" >&2
            exit 1
        fi
    done
    for change in 's/read(9, data@, false)/read(9, data@, true)/' \
        's/else { -1 }/else { -2 }/' \
        's/assert value == 7/assert value == 8/' \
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
echo 'ghost-choice-test passed with 15 refusals and 4 traps.'
