#!/bin/sh
set -eu
seed=$1
checked=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-slice-records.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Borrowed record slices failed (%s)\n' "$1" >&2; exit 1; }
build() {
    "$1" < "$2" > "$work/test.c" || fail "$2"
    set -- -std=c11 -DMAKOTO_TEST -Werror=return-type -O1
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
#[derive(Copy)]
struct Word { data: usize }
fn main() {}
#[test]
fn swaps() {
    let mut table: [Word; 2] = [Word { data: 3 }, Word { data: 8 }];
    slice_swap(&mut table, 1, 0);
    assert table[0].data == 8 && table[1].data == 3;
}
#file check
pub fn rotate(keys: &mut [Key]) -> bool {
    if keys.len() < 2 { return false; }
    let first = keys[0].value;
    slice_swap(&mut keys, 0, 1);
    keys[1].value == first
}
pub fn value(keys: &[Key]) -> usize {
    if keys.len() == 0 { return 0; }
    keys[0].value
}
#spec check
pub struct Key { pub value: usize }
pub fn rotate(keys: &mut [Key]) -> bool
    ensures keys.len() == old(keys).len()
    ensures keys.len() < 2 ==> !result;
pub fn value(keys: &[Key]) -> usize
    ensures keys.len() == 0 ==> result == 0;
example rotate([Key { value: 10 }, Key { value: 20 }] => [Key { value: 20 }, Key { value: 10 }]) admits true;
example rotate([] => []) admits false;
example rotate([Key { value: 0 }] => [Key { value: 0 }]) forbids true;
example value([Key { value: 10 }]) admits 10;
example value([]) forbids 7;
MKT
for tool in "$seed" "$checked"; do
    build "$tool" "$work/main.mkt"
    "$work/test"
done
trap_bad 's/slice_swap(\&mut table, 1, 0)/slice_swap(\&mut table, 2, 0)/'
trap_bad 's/keys.len() < 2 ==> !result/keys.len() < 2 ==> result/'
trap_bad 's/==> result == 0/==> result == 7/'
for change in 's/let first = keys\[0\].value;/let moved = keys[0]; let first = moved.value;/' \
    's/let first = keys\[0\].value;/keys[0] = keys[1]; let first = keys[0].value;/' \
    's/let first = keys\[0\].value;/let first = keys[0].other;/' \
    's/let first = keys\[0\].value;/let first = keys[true].value;/' \
    's/slice_swap(\&mut keys, 0, 1)/slice_swap(\&keys, 0, 1)/' \
    's/slice_swap(\&mut keys, 0, 1)/slice_swap(\&mut keys, true, 1)/' \
    's/slice_swap(\&mut keys, 0, 1)/slice_swap(\&mut keys, 0)/' \
    's/    keys\[0\].value$/    slice_swap(\&mut keys, 0, 1); keys[0].value/' \
    's/    keys\[0\].value$/    let v = keys[0]; v.value/' \
    's/pub value: usize/pub value: Vec<u8>/' \
    's/pub struct Key/#[linear] pub struct Key/'
do
    mutate "$change"
    rc=0
    "$checked" < "$work/bad.mkt" > "$work/test.c" 2> "$work/error" || rc=$?
    [ "$rc" = 1 ] || fail "$change"
    grep -q "unsupported or invalid" "$work/error" || fail "diagnostic $change"
done
echo "Borrowed record slices passed both modes, 3 traps and 11 refusals."
