#!/bin/sh
set -eu
seed=$1
checked=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-table-rows.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Record table check failed (%s)\n' "$1" >&2; exit 1; }
build() {
    "$1" < "$2" > "$work/test.c" || fail "$2"
    set -- -std=c11 -Werror=return-type -O1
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
    build "$tool" "$work/bad.mkt"
    rc=0
    "$work/test" > "$work/out" 2> "$work/err" || rc=$?
    [ "$rc" -eq 101 ] || fail "$1"
}
cat > "$work/main.mkt" <<'MKT'
#[derive(Copy)]
struct Row { values: [u64; 2], tag: u8 }
const FIRST: Row = Row { values: [1u64, 2u64], tag: 4 };
const LIST: [Row; 3] = [
    FIRST,
    Row { tag: 5, values: [9u64; 2] },
    Row { values: [9u64, 4u64], tag: 6 },
];
const COPIES: [Row; 2] = [FIRST; 2];
const EMPTY: [Row; 0] = [];
fn pick(i: usize) -> Row { LIST[i] }
fn main() {
    let mut left: [Row; 3] = LIST;
    let right: [Row; 3] = LIST;
    let same: [Row; 2] = COPIES;
    let empty: [Row; 0] = EMPTY;
    left[1] = LIST[2];
    let oldrow: Row = right[1];
    let changed: Row = left[1];
    let head: Row = same[0];
    assert oldrow.tag == 5 && oldrow.values[1] == 9;
    assert changed.tag == 6 && changed.values[1] == 4;
    assert head == FIRST;
    assert pick(1) == oldrow;
    assert EMPTY.len() == 0 && empty.len() == 0;
    assert LIST.len() == 3;
}
MKT
for tool in "$seed" "$checked"; do
    build "$tool" "$work/main.mkt"
    "$work/test"
    trap_bad 's/pick(1)/pick(3)/'
    trap_bad 's/left\[1\] = LIST\[2\]/left[1] = EMPTY[0]/'
    for change in 's/const LIST: \[Row; 3\]/const LIST: [Row; 4]/' \
        's/const LIST: \[Row; 3\]/const LIST: [Row; 2]/' \
        's/tag: 5/tag: false/' 's/9u64; 2/9u64; 3/' \
        's/tag: 5/other: 4/' 's/tag: 5/tag: 5, tag: 5/' \
        's/    FIRST,/    LIST,/' 's/    FIRST,/    pick(1),/' \
        's/\[FIRST; 2\]/[FIRST; 1]/' 's/\[FIRST; 2\]/[FIRST, FIRST; 2]/' \
        's/let right: \[Row; 3\]/let right: [Row; 4]/' \
        's/left\[1\] = LIST/LIST[1] = LIST/' 's/left\[1\] = LIST\[2\]/left[1] = LIST[true]/' \
        's/const EMPTY: \[Row; 0\]/const EMPTY: [Row; 1]/' \
        's/let right:/let LIST = 1u8; let right:/'
    do
        mutate "$change"
        rc=0
        "$tool" < "$work/bad.mkt" > "$work/test.c" 2> "$work/error" || rc=$?
        [ "$rc" = 1 ] || fail "$change"
    done
done
echo 'Record constants, independent copies, two bounds traps and 15 refusals passed in each mode.'
