#!/bin/sh
# A direct word field widens only to a declared ghost integer argument.
set -eu
test "$#" -gt 0
ulimit -c 0
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-ghost-field-test.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$work/input" <<'MKT'
mod model;
use model::Model;
fn normal(k: usize) -> usize { k }
fn check(k: usize, ghost observed: int, ghost live: bool) -> usize {
    proof {
        assert observed == k as int;
        assert live;
    }
    k
}
fn relay(ghost m: Model) -> usize {
    let a = check(7, m.entry as int, true);
    let b = model::check_other(7, m.entry as int);
    a + b
}
fn main() {
    let n = relay(Model { entry: 7, ready: true });
    assert n == 14;
}
#file model
pub fn check_other(k: usize, ghost observed: int) -> usize
    requires observed == k as int
{
    k
}
#spec model
#[derive(Copy)]
pub struct Model { pub entry: usize, pub ready: bool }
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
    for change in 's/check(7, m.entry as int/check(7, m.entry/' \
        's/check(7, m.entry as int/check(7, m.entry as usize/' \
        's/check(7, m.entry as int/check(7, m.ready as int/' \
        's/check(7, m.entry as int/check(7, m.missing as int/' \
        's/check(7, m.entry as int/check(7, m.entry.other as int/' \
        's/check(7, m.entry as int/check(7, m.entry() as int/' \
        's/check(7, m.entry as int/check(7, m.entry as int + 1/' \
        's/check(7, m.entry as int/check(7, m.entry as int as int/' \
        's/check(7, m.entry as int/check(7, \&m.entry as int/' \
        's/check(7, m.entry as int/check(m.entry, 7/' \
        's/check(7, m.entry as int/check(m.entry as int, 7/' \
        's/, m.entry as int, true/, 7, m.entry as int/' \
        's/model::check_other(7, m.entry as int)/normal(m.entry as int)/' \
        's/model::check_other(7, m.entry as int)/bad::check_other(7, m.entry as int)/' \
        's/ghost observed: int/observed: int/' \
        's/pub entry: usize/entry: usize/' \
        's/^    a + b$/    a + b + m.entry/' \
        's/^    a + b$/    let x = m.entry as int; a + b/'; do
        edit "$change"
        rc=0
        "$tool" < "$work/bad" > "$work/output.c" 2>"$work/log" || rc=$?
        if [ "$rc" != 1 ] || ! grep -q '^#error Makoto translation failed' "$work/output.c"; then
            echo "Expected rejection for $change ($rc)" >&2
            exit 1
        fi
    done
    for change in 's/check(7, m.entry/check(8, m.entry/' \
        's/check_other(7, m.entry/check_other(8, m.entry/' \
        's/m.entry as int, true/m.entry as int, false/' \
        's/entry: 7/entry: 8/'; do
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
echo 'ghost-field-test passed with 18 refusals and 4 traps.'
