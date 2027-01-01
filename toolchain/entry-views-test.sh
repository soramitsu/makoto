#!/bin/sh
# Mutable slices preserve entry state. A nested field borrow cannot
# escape the call or grant the callee the right to change its owner.
set -eu
test "$#" -ge 1
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-entry.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$work/row" <<'MKT'
mod table;
fn main() { table::exercise(); }
#file table
fn stamp(rows: &mut [Row], i: usize, fresh: Row)
    requires i < rows.len()
    requires rows[i] != fresh
    ensures rows.len() == old(rows).len()
    ensures rows[i] == fresh
    ensures forall |j in 0..i| rows[j] == old(rows)[j]
{
    rows[i] = fresh;
    proof { assert changed(old(rows), rows, i as int); }
}
pub fn exercise() {
    let mut cells = [Row { value: 11 }; 3];
    stamp(&mut cells, 2, Row { value: 12 });
    proof { assert ordered(cells@); }
}
#spec table
#[derive(Copy)]
pub struct Row { pub value: usize }
spec fn changed(a: Seq<Row>, b: Seq<Row>, i: int) -> bool {
    0 <= i && i < a.len() && a.len() == b.len() && a[i] != b[i]
}
spec fn ordered(a: Seq<Row>) -> bool {
    a.len() == 3 && a[0].value == 11 && a[1].value == 11 && a[2].value == 12
}
pub fn exercise();
MKT
cat > "$work/proj" <<'MKT'
struct Fields { names: Vec<Vec<u8>>, key: Vec<u8> }
fn count(rows: &Vec<Vec<u8>>) -> usize { rows.len() }
fn both(a: &Vec<Vec<u8>>, b: &Vec<Vec<u8>>) -> bool { a.len() == b.len() }
fn insert(fields: &mut Fields) -> bool uses alloc
    ensures result ==> fields.names.len() == old(fields).names.len() + 1
{
    let n = count(&fields.names);
    let ok = vec_try_reserve(&mut fields.names, 1);
    if !ok { return false; }
    let row: Vec<u8> = vec_new();
    vec_push(&mut fields.names, row);
    count(&fields.names) == n + 1
}
fn main() uses alloc {
    let names: Vec<Vec<u8>> = vec_new();
    let key: Vec<u8> = vec_new();
    let mut fields = Fields { names: names, key: key };
    let a = insert(&mut fields);
    let b = insert(&mut fields);
    assert a && b;
    let n = count(&fields.names);
    assert n == 2;
}
MKT
cat > "$work/signed" <<'MKT'
mod table;
fn main() {
    let mut data = [-2i64, 7i64];
    table::fill(&mut data);
    assert data[0] == 9 && data[1] == 7;
}
#file table
fn write(values: &mut [i64], i: usize, value: i64)
    requires i < values.len()
    ensures values[i] == value
    ensures values.len() == old(values).len()
    ensures forall |j in 0..i| values[j] == old(values)[j]
{
    values[i] = value;
}
fn first(values: &[i64]) -> i64 { values[0] }
fn together(values: &mut [i64], other: &[i64]) { values[0] = other[0]; }
pub fn fill(values: &mut [i64]) {
    write(&mut values, 0, 9);
    let n = first(&values);
    assert n == 9;
    proof { assert replaced(old(values), values); }
}
#spec table
spec fn replaced(before: Seq<i64>, after: Seq<i64>) -> bool {
    before.len() == 2 && after.len() == 2 && before[0] == -2 && after[0] == 9 && before[1] == after[1]
}
pub fn fill(values: &mut [i64])
    requires values.len() == 2 && values[0] == -2
    ensures replaced(old(values), values);
MKT

build() {
    "$tool" < "$1" > "$work/code.c"
    set -- -std=c11 -O0 -Werror=return-type -Werror=incompatible-pointer-types
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" "$work/code.c" -o "$work/run"
}
edit() {
    sed "$2" "$work/$1" > "$work/change"
    if cmp -s "$work/change" "$work/$1"; then echo "Edit missing $2" >&2; exit 1; fi
}
reject() {
    edit "$@"
    rc=0
    "$tool" < "$work/change" > "$work/output.c" 2>"$work/log" || rc=$?
    if [ "$rc" != 1 ] || ! grep -q '^#error Makoto translation failed' "$work/output.c"; then
        echo "Expected rejection of $1 $2 ($rc)" >&2
        exit 1
    fi
}
traps() {
    edit "$@"
    build "$work/change"
    rc=0
    "$work/run" > "$work/out" 2>"$work/log" || rc=$?
    if [ "$rc" != 101 ] || ! grep -q 'Makoto runtime check failed' "$work/log"; then
        echo "Expected runtime check for $1 $2 ($rc)" >&2
        exit 1
    fi
}
for tool do
    for input in signed row proj; do build "$work/$input"; "$work/run"; done
    reject row 's/changed(old(rows)/changed(old(rows[i])/'
    reject row 's/changed(old(rows)/changed(old(cells)/'
    reject row 's/changed(old(rows)/changed(old(rows, rows)/'
    reject row 's/ordered(cells@)/ordered(old(cells))/'
    reject signed 's/let mut data/let data/'
    reject signed 's/fill(\&mut data)/fill(\&data)/'
    reject signed 's/values: \&mut \[i64\]/values: \&mut [i64;2]/'
    reject signed 's/values: \&mut \[i64\]/values: \&mut [i64/'
    reject signed 's/values: \&mut \[i64\]/values: \&mut [i64,]/'
    reject signed 's/values: \&mut \[i64\]/values: \&[i64]/'
    reject signed 's/let n = first/let alias: \&mut [i64] = \&mut values; let n = first/'
    reject signed 's/let n = first/together(\&mut values, \&values); let n = first/'
    reject signed 's/old(values), values/old(values[0]), values/'
    reject signed 's/let n = first(\&values)/let n = first(\&mut values)/'
    reject signed 's/let n = first(\&values)/let n = first(\&values[1..2]) + true/'
    reject signed 's/fn first/fn escape(a: \&mut [i64]) -> \&mut [i64] { \&mut a } fn first/'
    reject proj 's/count(\&fields.names)/count(\&fields.key)/'
    reject proj 's/count(\&fields.names)/count(\&fields.missing)/'
    reject proj 's/count(\&fields.names)/count(\&mut fields.names)/'
    reject proj 's/let n = count/let clash = both(\&fields.names, \&fields.names); let n = count/'
    traps row 's/a\[i\] != b\[i\]/a[i] == b[i]/'
    traps row 's/changed(old(rows), rows, i as int)/old(rows)[rows.len()] == rows[i]/'
    traps signed 's/let n = first(\&values)/let n = first(\&values[2..2])/'
    traps signed 's/write(\&mut values, 0, 9)/write(\&mut values, 2, 9)/'
    traps signed 's/before\[0\] == -2/before[0] == 9/'
    traps signed 's/replaced(old(values), values); }/old(values)[2] == values[1]; }/'
    traps proj 's/old(fields).names.len() + 1/old(fields).names.len() + 2/'
done
echo 'Slice entry values and queue fields passed with 20 refusals and seven traps.'
