#!/bin/sh
set -eu
seed=$1
checked=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-record-loan.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Proof snapshots of borrowed records failed (%s)\n' "$1" >&2; exit 1; }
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
fn main() {
    let mut r = check::Cell { bytes: [4u8, 3], count: 1 };
    check::change(&mut r);
    assert r.count == 2 && r.bytes[0] == 5;
}
#file check
pub fn change(r: &mut Cell) {
    ghost let before = r;
    r.bytes[0] = 5;
    r.count += 1;
    proof { changed(before, r); }
}
#spec check
pub struct Cell { pub bytes: [u8; 2], pub count: usize }
pub struct Other { pub bytes: [u8; 2], pub count: usize }
pub fn change(r: &mut Cell)
    requires r.count == 1 && r.bytes[0] == 4
    ensures r.count == 2 && r.bytes[0] == 5;
#proof check
lemma changed(older: Cell, newer: Cell)
    requires older.count == 1 && newer.count == 2
    requires older.bytes[0] == 4 && newer.bytes[0] == 5
    ensures older.bytes[0] != newer.bytes[0]
{
    assert older.bytes[0] != newer.bytes[0];
}
MKT
for tool in "$seed" "$checked"; do
    build "$tool" "$work/main.mkt"
    "$work/test"
done
trap_bad 's/older.count == 1/older.count == 2/'
trap_bad 's/older.bytes\[0\] == 4/older.bytes[0] == 5/'
trap_bad 's/changed(before, r)/changed(r, r)/'
for change in 's/older: Cell/older: Other/' \
    's/before = r;/before = r@;/' \
    's/before = r;/before = r.bytes;/' \
    's/changed(before, r)/changed(\&before, r)/' \
    's/changed(before, r)/changed(missing, r)/' \
    's/r.count += 1;/before.count += 1;/' \
    's/r.count += 1;/r.count = before.count;/' \
    's/r.count += 1;/r.count += before[0].len();/' \
    's/r.count += 1;/let escape: Cell = before;/'
do
    mutate "$change"
        rc=0
        "$checked" < "$work/bad.mkt" > "$work/test.c" 2> "$work/error" || rc=$?
        [ "$rc" = 1 ] || fail "$change"
        grep -q "unsupported or invalid" "$work/error" || fail "diagnostic $change"
done
echo "Proof snapshots of borrowed records passed both modes, 3 traps and 9 refusals."
