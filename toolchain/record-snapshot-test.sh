#!/bin/sh
set -eu
seed=$1
checked=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-record-snapshot.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'record-snapshot check failed (%s)\n' "$1" >&2; exit 1; }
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
    ghost let before = record;
    record.bytes[0] = 5;
    record.count += 1;
    proof { changed(before, record); }
    true
}
#spec check
#[derive(Copy)]
struct Cell { bytes: [u8; 2], count: usize }
#[derive(Copy)]
struct Other { bytes: [u8; 2], count: usize }
pub fn sample(x: u8) -> bool requires x == 4 ensures result;
#proof check
lemma changed(older: Cell, newer: Cell)
    requires older.count == 1 && newer.count == 2
    requires older.bytes[0] == 4 && newer.bytes[0] == 5
    ensures older.bytes[0] != newer.bytes[0]
{
    assert older.bytes[0] != newer.bytes[0];
}
MKT
# A ghost copy of inline storage leaves the executable owner intact.
sed '/^#\[derive(Copy)\]$/d' "$work/main.mkt" > "$work/owned.mkt"
for tool in "$seed" "$checked"; do
    for input in "$work/main.mkt" "$work/owned.mkt"; do
        build "$tool" "$input"
        "$work/test"
    done
done
trap_bad 's/older.count == 1/older.count == 2/'
trap_bad 's/older.bytes\[0\] == 4/older.bytes[0] == 5/'
trap_bad 's/newer.bytes\[0\] == 5/newer.bytes[0] == 4/'
for change in 's/older: Cell/older: Other/' \
    's/before = record;/before = record@;/' \
    's/ghost let before = record;/ghost let before = record.bytes;/' \
    's/changed(before, record)/changed(missing, record)/' \
    's/    true/    before.count == 1/' \
    's/    true/    let leak: Cell = before; true/' \
    's/    true/    before.count = 2; true/' \
    's/\#\[derive(Copy)\]//;s/record.count += 1;/let moved = record; record.count += 1;/'
do
    mutate "$change"
    rc=0
    "$checked" < "$work/bad.mkt" > "$work/test.c" 2> "$work/error" || rc=$?
    [ "$rc" = 1 ] || fail "$change"
    grep -q "unsupported or invalid" "$work/error" || fail "diagnostic $change"
done
echo "Record snapshots passed both modes, 3 traps and 8 refusals."
