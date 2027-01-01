#!/bin/sh
set -eu
seed=$1
checked=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-nested-snapshot.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Nested proof snapshots failed (%s)\n' "$1" >&2; exit 1; }
build() {
    "$1" < "$2" > "$work/test.c" || fail "$2"
    set -- -std=c11 -Werror=return-type -Werror=incompatible-pointer-types -O1
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" "$work/test.c" -o "$work/test"
}
mutate() {
    sed "$1" "$work/main.mkt" > "$work/bad.mkt"
    if cmp -s "$work/main.mkt" "$work/bad.mkt"; then fail "$1 absent"; fi
}
trap_bad() {
    mutate "$1"
    build "$checked" "$work/bad.mkt"
    rc=0
    "$work/test" > "$work/out" 2> "$work/err" || rc=$?
    [ "$rc" -eq 101 ] || fail "$1"
}
cat > "$work/main.mkt" <<'MKT'
mod check;
fn main() { let ok = check::sample(4); assert ok; }
#file check
pub fn sample(x: u8) -> bool {
    let mut record = Cell { bytes: [x, 3u8], count: 1 };
    let mut c = Cursor { cell: record, end: 8, ok: true };
    ghost let before = c;
    c.end += 1;
    proof { changed(before, c); }
    true
}
#spec check
struct Cell { bytes: [u8; 2], count: usize }
struct Cursor { cell: Cell, end: usize, ok: bool }
pub fn sample(x: u8) -> bool requires x == 4 ensures result;
#proof check
lemma changed(older: Cursor, newer: Cursor)
    requires older.end == 8 && newer.end == 9
    ensures older.end != newer.end
{
    assert older.end != newer.end;
}
MKT
for tool in "$seed" "$checked"; do
    build "$tool" "$work/main.mkt"
    "$work/test"
done
trap_bad 's/older.end == 8/older.end == 9/'
trap_bad 's/newer.end == 9/newer.end == 8/'
for change in 's/before = c;/before = c@;/' \
    's/before = c;/before = c.cell;/' \
    's/before = c;/before = record;/' \
    's/    true/    before.ok/' \
    's/    true/    before.end = 5; true/' \
    's/    true/    let leak: Cursor = before; true/' \
    's/    true/    let leak = before; true/' \
    's/    true/    let leak = before.cell; true/' \
    's/older: Cursor/older: Cell/' \
    's/changed(before, c)/changed(before, missing)/'
do
    mutate "$change"
        rc=0
        "$checked" < "$work/bad.mkt" > "$work/test.c" 2> "$work/error" || rc=$?
        [ "$rc" = 1 ] || fail "$change"
        grep -q "unsupported or invalid" "$work/error" || fail "diagnostic $change"
done
echo "Nested proof snapshots passed both modes, 2 traps and 10 refusals."
