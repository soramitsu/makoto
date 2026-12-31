#!/bin/sh
# Nested Copy fields participate in sequence equality and checked updates.
set -eu
test "$#" -gt 0
ulimit -c 0
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-nested-update-test.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$work/input" <<'MKT'
mod model;
use model::Band;
use model::Visit;
fn verify(ghost v: Seq<Visit>) -> usize {
    let saved = Band { lo: 4, hi: 8 };
    let changed = Band { lo: 4, hi: 9 };
    let x = Visit { state: 1, delay: 2, saved: saved };
    let y = Visit { state: 1, delay: 2, saved: changed };
    proof {
        model::same(v, 0, 8, 1);
        model::same(v, 1, 12, 1);
        assert v.len() == 2;
        assert v[0] == x;
        assert v.update(0, y).len() == v.len();
        assert v.update(0, y)[0] == y;
        assert v.update(0, y)[1] == v[1];
        assert v.update(0, y)[0].delay == 2;
        assert v.update(0, y) != v;
        assert v.update(0, x) == v;
        assert v[0] == x;
    }
    2
}
fn inspect(rows: &[Visit]) -> usize {
    verify(rows@)
}
fn main() {
    let saved = Band { lo: 4, hi: 8 };
    let rows = [Visit { state: 1, delay: 2, saved: saved }, Visit { state: 1, delay: 3, saved: saved }];
    let n = inspect(&rows);
    assert n == 2;
}
#file model
#spec model
#[derive(Copy)]
pub struct Band { pub lo: i64, pub hi: i64 }
#[derive(Copy)]
pub struct Visit { pub state: usize, pub delay: usize, pub saved: Band }
#proof model
pub lemma same(v: Seq<Visit>, i: int, t: usize, j: int)
    requires 0 <= i && i < v.len() && 0 <= j && j < v.len()
    ensures v.update(i, Visit { state: v[i].state, delay: t, saved: v[i].saved }).len() == v.len()
    ensures v.update(i, Visit { state: v[i].state, delay: t, saved: v[i].saved })[j].saved == v[j].saved
    ensures v.update(i, Visit { state: v[i].state, delay: t, saved: v[i].saved })[j].state
        == v[j].state
    ensures j == i
        ==> v.update(i, Visit { state: v[i].state, delay: t, saved: v[i].saved })[j].delay == t
    ensures j != i
        ==> v.update(i, Visit { state: v[i].state, delay: t, saved: v[i].saved })[j].delay
            == v[j].delay
{
    let x = Visit { state: v[i].state, delay: t, saved: v[i].saved };
    if j == i {
        assert v.update(i, x)[j] == x;
    } else {
        assert v.update(i, x)[j] == v[j];
    }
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
    for change in 's/v.update(0, y).len()/v.update(false, y).len()/' \
        's/v.update(0, y).len()/v.update(0, changed).len()/' \
        's/v.update(0, y).len()/v.update(0, y).len(1)/' \
        's/v.update(0, y).len()/v.update(0, y).length()/' \
        's/v.update(0, y).len()/v.update(0, y).len().len()/' \
        's/v.update(0, y).len()/v.update(0, y).len/' \
        's/v.update(0, y).len()/v.update(0, missing).len()/' \
        's/v.update(0, y)\[0\] == y/v.update(0, y)[0] == changed/' \
        's/v.update(0, y)\[0\].delay/v.update(0, y)[0].missing/' \
        's/v.update(0, y) != v/v.update(0, y) < v/' \
        's/saved: v\[i\].saved/saved: v[i].delay/' \
        's/\.saved == v\[j\].saved/.saved == v[j]/' \
        's/\.saved == v\[j\].saved/.saved == v[j].unknown/' \
        's/^    2$/    v.update(0, y).len()/' \
        's/^    2$/    v.update(0, y)[0].delay/'; do
        edit "$change"
        rc=0
        "$tool" < "$work/bad" > "$work/output.c" 2>"$work/log" || rc=$?
        if [ "$rc" != 1 ] || ! grep -q '^#error Makoto translation failed' "$work/output.c"; then
            echo "Expected rejection for $change ($rc)" >&2
            exit 1
        fi
    done
    for change in 's/v.update(0, y).len()/v.update(2, y).len()/' \
        's/v.update(0, y).len() == v.len()/v.update(0, y).len() != v.len()/' \
        's/v.update(0, y)\[0\] == y/v.update(0, y)[0] == x/' \
        's/v.update(0, y)\[1\] == v\[1\]/v.update(0, y)[2] == v[1]/' \
        's/v.update(0, y) != v/v.update(0, y) == v/' \
        's/\.saved == v\[j\].saved/.saved != v[j].saved/' \
        's/\.delay == t/.delay != t/' \
        's/== v\[j\].delay/!= v[j].delay/' \
        's/model::same(v, 0, 8, 1)/model::same(v, 2, 8, 1)/' \
        's/lo: 4, hi: 9/lo: 4, hi: 8/'; do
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
echo 'nested-update-test passed with 15 refusals and 10 traps.'
