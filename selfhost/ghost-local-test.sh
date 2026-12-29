#!/bin/sh
# Whole arguments may flow to same-module ghost formals.
set -eu
test "$#" -gt 0
ulimit -c 0
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-ghost-local.XXXXXXXX")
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
fn visible(flag: bool) -> bool { flag }
fn matched(ghost refs: Seq<Row>, ghost active: bool, ghost m: Model) -> bool {
    proof { assert active && m.entry == 7 && refs.len() == 2; }
    true
}
fn inspect(n: usize, ghost refs: Seq<Row>, ghost active: bool, ghost m: Model) -> usize
    requires n == 3 && refs.len() == 2 && active && m.entry == 7
    ensures result == n
{
    proof { assert refs.len() == 2; }
    n
}
fn relay(ghost refs: Seq<Row>, ghost active: bool, ghost m: Model) -> usize {
    if !matched(refs, active, m) { return 1; }
    let answer = inspect(choose(1, 2), refs, active, m);
    answer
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
#spec sink
#[derive(Copy)]
pub struct Row { pub value: usize }
#[derive(Copy)]
pub struct Model { pub entry: usize }
pub fn visible(flag: bool) -> bool ensures result == flag;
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
    for change in 's/if !matched/if visible(active) { return 2; } if !matched/' \
        's/if !matched/if sink::visible(active) { return 2; } if !matched/' \
        's/if !matched/if active { return 2; } if !matched/' \
        's/if !matched/if visible(active) { return refs.len(); } if !matched/' \
        's/if !matched/if !sink::matched/' 's/if !matched/if !missing/' \
        's/if !matched(refs, active/if !matched(refs, visible(active)/' \
        's/if !matched(refs, active/if !matched(refs, !active/' \
        's/if !matched(refs, active/if !matched(refs@, active/' \
        's/choose(1, 2)/choose(m.entry, 2)/' 's/choose(1, 2)/choose(1, refs.len())/' \
        's/choose(1, 2), refs/choose(1, 2), m/' 's/^    answer$/    m.entry/' \
        's/^    answer$/    let saved = active; answer/' 's/^    n$/    refs.len()/' \
        's/relay(data@/relay(data/'; do
        edit "$change"
        rc=0
        "$tool" < "$work/bad" > "$work/output.c" 2>"$work/log" || rc=$?
        if [ "$rc" != 1 ] || ! grep -q '^makoto-seed: unsupported or invalid source near:' "$work/log" ||
            "${CC:-cc}" -std=c11 -fsyntax-only "$work/output.c" > "$work/cc" 2>&1; then
            echo "Expected rejection for $change ($rc)" >&2
            exit 1
        fi
    done
    for change in 's/relay(data@, true/relay(data@, false/' 's/entry: 7/entry: 8/' \
        's/assert refs.len() == 2/assert refs.len() == 1/' 's/ensures result == n/ensures result != n/'; do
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
echo 'Local ghost forwarding passed with 16 refusals and four traps.'
