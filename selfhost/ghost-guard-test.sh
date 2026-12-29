#!/bin/sh
# Short-circuit calls still require the exact declared ghost arguments.
set -eu
test "$#" -gt 0
ulimit -c 0
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-ghost-guard-test.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$work/input" <<'MKT'
mod model;
use model::Row;
use model::Model;
fn visible(flag: bool) -> bool { flag }
fn matched(ghost refs: Seq<Row>, ghost active: bool, ghost m: Model) -> bool {
    proof {
        assert active;
        assert m.entry == 7;
        assert refs.len() == 2;
    }
    true
}
fn relay(ghost refs: Seq<Row>, ghost active: bool, ghost m: Model) -> usize {
    if false && matched(refs, false, m) { return 0; }
    if !(true || matched(refs, false, m)) { return 0; }
    if false || matched(refs, active, m) {
        if true && matched(refs, active, m) { return 3; }
    }
    0
}
fn call(data: &[Row]) -> usize {
    relay(data@, true, Model { entry: 7 })
}
fn main() {
    let rows = [Row { value: 7 }, Row { value: 8 }];
    let n = call(&rows);
    assert n == 3;
}
#file model
#spec model
#[derive(Copy)]
pub struct Row { pub value: usize }
#[derive(Copy)]
pub struct Model { pub entry: usize }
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
    for change in 's/matched(refs, false, m)/visible(active)/' \
        's/matched(refs, active, m)/visible(active)/' \
        's/matched(refs, active, m)/active/' \
        's/matched(refs, active, m)/matched(refs, visible(active), m)/' \
        's/matched(refs, active, m)/matched(refs, !active, m)/' \
        's/matched(refs, active, m)/matched(refs, active, active)/' \
        's/matched(refs, active, m)/matched(refs@, active, m)/' \
        's/return 3;/return refs.len();/' \
        's/return 3;/return m.entry;/' \
        's/entry: 7/entry: true/'; do
        edit "$change"
        rc=0
        "$tool" < "$work/bad" > "$work/output.c" 2>"$work/log" || rc=$?
        if [ "$rc" != 1 ] || ! grep -q '^#error Makoto translation failed' "$work/output.c"; then
            echo "Expected rejection for $change ($rc)" >&2
            exit 1
        fi
    done
    for change in 's/if false \&\& matched/if true \&\& matched/' \
        's/!(true ||/!(false ||/' \
        's/relay(data@, true/relay(data@, false/' \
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
echo 'ghost-guard-test passed with 10 refusals and 4 traps.'
