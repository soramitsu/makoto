#!/bin/sh
set -eu
seed=$1
checked=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-record-index.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Record index check failed (%s)\n' "$1" >&2; exit 1; }
build() {
    "$1" < "$2" > "$work/test.c" || fail "$2"
    cc -std=c11 -Werror=return-type -O1 "$work/test.c" -o "$work/test"
}
mutate() {
    sed "$1" "$work/main.mkt" > "$work/bad.mkt"
    if cmp -s "$work/main.mkt" "$work/bad.mkt"; then fail "$1 absent"; fi
}
reject() {
    mutate "$1"
    rc=0
    "$checked" < "$work/bad.mkt" > "$work/bad.c" 2> "$work/err" || rc=$?
    [ "$rc" -eq 1 ] || fail "$1"
}
cat > "$work/main.mkt" <<'MKT'
mod limits;
mod table;
fn main() uses alloc {
    assert table::read(0) == 7;
}
#file limits
pub fn first() -> usize { START }
#file table
fn take(data: &[Cell], i: usize) -> u8 {
    let value = data[i].code;
    value
}
pub fn read(i: usize) -> u8 {
    let mut data: Vec<Cell> = vec_new();
    if !vec_try_reserve(&mut data, 1) { return 0; }
    vec_push(&mut data, Cell { code: SEVEN });
    let v = take(&data, i);
    assert v == data[i].code;
    v
}
#spec limits
pub const START: usize = 0;
pub fn first() -> usize ensures result == START;
#spec table
#[derive(Copy)] pub struct Cell { pub code: u8 }
pub const SEVEN: u8 = 7;
pub fn read(i: usize) -> u8 uses alloc
    ensures result == 0 || result == SEVEN;
example read(limits::START) == SEVEN;
example read(0) != 9;
MKT
for tool in "$seed" "$checked"; do
    build "$tool" "$work/main.mkt"
    "$work/test"
    mutate 's/table::read(0)/table::read(1)/'
    build "$tool" "$work/bad.mkt"
    rc=0
    "$work/test" </dev/null > "$work/log" 2>&1 || rc=$?
    [ "$rc" = 101 ] || fail 'Index bounds'
done
"$checked" < "$work/main.mkt" > "$work/test.c"
[ "$(grep -c '^m_bool admitted=' "$work/test.c")" = 2 ]
cc -std=c11 -O1 -Werror=return-type -DMAKOTO_TEST "$work/test.c" -o "$work/test"
"$work/test"
reject 's/data\[i\].code/data[i].bad/'
reject 's/data\[i\].code/data[true].code/'
reject 's/data\[i\].code/data[0..1].code/'
reject 's/data\[i\].code/data[i].code.code/'
reject 's/data\[i\].code/data[i].code()/'
reject 's/limits::START/i/'
reject 's/limits::START/limits::MISSING/'
reject 's/limits::START/SEVEN/'
reject 's/^example read(limits::START) == SEVEN;/example read(limits::START) == limits::START;/'
reject 's/^example read(limits::START) == SEVEN;/example read(limits::START) == i;/'
printf 'Scalar fields of indexed records, example constants and ten refusals passed.\n'
