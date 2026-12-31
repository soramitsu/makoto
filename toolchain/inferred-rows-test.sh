#!/bin/sh
# Exercise inferred Copy arrays and snapshots passed to sequence predicates.
set -eu
seed=$1
checked=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-row-inference.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Sequence model test failed (%s)\n' "$1" >&2; exit 1; }
build() {
    "$1" < "$2" > "$work/app.c" || fail "$2"
    set -- -std=c11 -Werror=return-type -Werror=incompatible-pointer-types -O0
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" "$work/app.c" -o "$work/app"
}
mutate() {
    sed "$2" "$work/$1" > "$work/bad"
    if cmp -s "$work/$1" "$work/bad"; then fail "absent $2"; fi
}
reject() {
    mutate "$1" "$2"
    rc=0
    "$checked" < "$work/bad" > "$work/bad.c" 2> "$work/error" || rc=$?
    [ "$rc" = 1 ] || fail "$2"
    grep -q '^#error Makoto translation failed' "$work/bad.c" || fail "partial translation $2"
}
trap_case() {
    mutate "$1" "$2"
    build "$checked" "$work/bad"
    rc=0
    "$work/app" > "$work/out" 2> "$work/error" || rc=$?
    [ "$rc" = 101 ] || fail "$2"
}
cat > "$work/rows" <<'MKT'
#[derive(Copy)] struct Row { i: usize, touched: bool }
#[derive(Copy)] struct Other { i: usize, touched: bool }
struct Resource { i: usize, touched: bool }
fn read(rows: &[Row], i: usize) -> usize { rows[i].i }
fn fill(rows: &mut [Row], i: usize) {
    rows[i] = Row { i: i, touched: true };
}
fn main() {
    let mut block = [Row { i: 9, touched: false }; 256];
    let empty = [Row { i: 7, touched: true }; 0];
    let pair = [Row { i: 1, touched: true }, Row { i: 2, touched: false }];
    assert empty.len() == 0;
    assert block.len() == 256;
    fill(&mut block, 17);
    let n = read(&block, 17);
    let before = read(&block, 16);
    let tail = read(&pair, 1);
    assert n == 17 && before == 9 && tail == 2;
    assert block[17].touched;
}
MKT
cat > "$work/view" <<'MKT'
mod counter;
fn main() {
    let mut slots = [3usize, 6usize];
    counter::install(&mut slots);
    assert slots[0] == 8;
}
#file counter
pub fn install(slots: &mut [usize]) {
    slots[0] = 8;
    proof { assert updated(old(slots), slots); }
}
#spec counter
spec fn updated(a: Seq<usize>, b: Seq<usize>) -> bool {
    a.len() == 2 && b.len() == 2 && a[0] == 3 && b[0] == 8 && a[1] == b[1]
}
pub fn install(slots: &mut [usize])
    requires slots.len() == 2 && slots[0] == 3
    ensures updated(old(slots), slots);
MKT
for tool in "$seed" "$checked"; do
    for name in rows view; do
        build "$tool" "$work/$name"
        "$work/app"
    done
done
for change in 's/; 256]/; 1025]/' 's/; 256]/; 1 + 2]/' 's/; 256]/; true]/' \
    's/; 256]/; 2, 3]/' 's/Row { i: 2/Other { i: 2/' \
    's/Row { i: 7/Resource { i: 7/' 's/Row { i: 7/Row { i: true/' \
    's/let mut block/let block/' 's/17);/true);/' 's/; 0]/; 0,]/'; do
    reject rows "$change"
done
for change in 's/old(slots)/old(unknown)/' 's/old(slots)/old(slots[0])/' 's/old(slots)/old(slots, slots)/' \
    's/requires slots.len()/requires updated(old(slots), slots) \&\& slots.len()/'; do
    reject view "$change"
done
trap_case rows 's/fill(&mut block, 17)/fill(\&mut block, 256)/'
trap_case rows 's/read(&pair, 1)/read(\&pair, 2)/'
trap_case view 's/a\[0\] == 3/a[0] == 8/'
trap_case view 's/ensures updated/ensures !updated/'
echo 'Inferred rows and entry views passed, including 14 refusals and four traps.'
