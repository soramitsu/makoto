#!/bin/sh
# A shared borrow keeps the vector owner. A fresh optional queue may
# move once into a local only when the other arm exits the function.
set -eu
test "$#" -gt 0
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-borrowed-queue.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$tmp/valid" <<'MKT'
fn packed(ok: bool) -> Option<Vec<Vec<u8>>> uses alloc {
    let mut data: Vec<Vec<u8>> = vec_new();
    let ready = vec_try_reserve(&mut data, 1);
    if !ready { return None; }
    let mut row: Vec<u8> = vec_new();
    let room = vec_try_reserve(&mut row, 1);
    if !room { return None; }
    vec_push(&mut row, 91);
    vec_push(&mut data, row);
    if !ok { return None; }
    Some(data)
}
fn first(row: &[u8]) -> u8 {
    row[0]
}
fn inspect(pos: usize, rows: &Vec<Vec<u8>>) -> u8 {
    first(&rows[pos])
}
fn again(items: &Vec<Vec<u8> >, pos: usize) -> u8 {
    if items.len() == 0 { return 0; }
    inspect(pos, &items)
}
fn sample(ok: bool, index: usize) -> u8 uses alloc {
    let owned = match packed(ok) {
        Some(table) => table,
        None => { return 0; },
    };
    again(&owned, index)
}
fn main() uses alloc {
    assert sample(true, 0) == 91;
    assert sample(false, 0) == 0;
}
MKT
build() {
    "$compiler" < "$1" > "$tmp/code.c"
    "${CC:-cc}" -std=c11 -Werror=return-type -Werror=incompatible-pointer-types \
        -fsanitize=address,undefined -fno-sanitize-recover=all "$tmp/code.c" -o "$tmp/run"
}
mutate() {
    sed "$1" "$tmp/valid" > "$tmp/changed"
    if cmp -s "$tmp/valid" "$tmp/changed"; then echo "No edit for $1" >&2; exit 1; fi
}
reject() {
    mutate "$1"
    rc=0
    "$compiler" < "$tmp/changed" > "$tmp/rejected.c" 2> "$tmp/log" || rc=$?
    if [ "$rc" != 1 ] || ! grep -q 'unsupported or invalid' "$tmp/log"; then
        echo "Expected compiler rejection for $1 (status $rc)" >&2
        exit 1
    fi
}
for compiler do
    build "$tmp/valid"
    "$tmp/run"
    reject 's/items: \&Vec<Vec<u8> >/items: \&[Vec<u8>]/'
    reject 's/rows: \&Vec<Vec<u8>>/rows: \&Vec<Vec<u32>>/'
    reject 's/rows: \&Vec<Vec<u8>>/rows: \&Vec<Vec<u8>/'
    reject 's/rows: \&Vec<Vec<u8>>/rows: \&Vec<Vec<u8>>>/'
    reject 's/rows: \&Vec<Vec<u8>>/rows: \&mut Vec<Vec<u8>>/'
    reject 's/inspect(pos, \&items)/inspect(pos, items)/'
    reject 's/inspect(pos, \&items)/inspect(pos, \&mut items)/'
    reject 's/first(\&rows\[pos\])/rows[pos] = vec_new(); first(\&rows[pos])/'
    reject 's/first(\&rows\[pos\])/let saved: \&Vec<Vec<u8>> = \&rows; first(\&rows[pos])/'
    reject 's/Some(table) => table/Some(table) => vec_new()/'
    reject 's/Some(table) => table/Some(table) => owned/'
    reject 's/Some(table) => table/Some(_) => table/'
    reject 's/None => { return 0; }/None => { vec_new() }/'
    reject 's/None => { return 0; }/None => { return false; }/'
    reject 's/let owned = match packed(ok)/let old = packed(ok); let owned = match old/'
    mutate 's/assert sample(true, 0) == 91;/let bad = sample(true, 1);/'
    build "$tmp/changed"
    rc=0
    "$tmp/run" > "$tmp/log" 2>&1 || rc=$?
    test "$rc" = 101
    grep -q 'Makoto runtime check failed' "$tmp/log"
done
echo 'Shared byte queues passed a fresh move, both outcomes, fifteen refusals and a bounds check.'
