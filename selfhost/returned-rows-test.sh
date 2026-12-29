#!/bin/sh
# A fresh owner moves into the local on success. The failure path
# exits before the binding is introduced. A move never copies a row.
set -eu
test "$#" -ge 1
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-returned-rows.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$work/input" <<'MKT'
#[derive(Copy)]
struct Row { value: u32 }
#[derive(Copy)]
struct Other { value: u32 }
fn rows(n: u32) -> Option<Vec<Row>> uses alloc {
    if n == 0 { return None; }
    let mut out: Vec<Row> = vec_new();
    let ok = vec_try_reserve(&mut out, 1);
    if !ok { return None; }
    let r = Row { value: n };
    vec_push(&mut out, r);
    Some(out)
}
fn load(n: u32) -> bool uses alloc {
    let items = match rows(n) {
        Some(list) => list,
        None => { return false; },
    };
    if items.len() != 1 { return false; }
    items[0].value == n
}
fn main() uses alloc {
    let yes = load(7);
    let no = load(0);
    assert yes && !no;
}
MKT
cat > "$work/owned" <<'MKT'
mod table;
fn find(bytes: &[u8], n: usize) -> bool uses alloc {
    let items = match table::lookup(&bytes, n) {
        Some(list) => list,
        None => { return false; },
    };
    if items.len() != 1 { return false; }
    items[0].value == bytes[n]
}
fn main() uses alloc {
    let yes = find(b"ab", 1);
    let no = find(b"a", 1);
    assert yes && !no;
}
#file table
pub fn lookup(data: &[u8], index: usize) -> Option<Vec<Entry>> {
    if index >= data.len() { return None; }
    let mut rows: Vec<Entry> = vec_new();
    let ok = vec_try_reserve(&mut rows, 1);
    if !ok { return None; }
    let row = Entry { value: data[index] };
    vec_push(&mut rows, row);
    Some(rows)
}
#spec table
pub struct Entry { pub value: u8 }
pub fn lookup(data: &[u8], index: usize) -> Option<Vec<Entry>> uses alloc;
MKT
for tool do
    for source in input owned; do
        "$tool" < "$work/$source" > "$work/output.c"
        (
            set -- -std=c11 -Werror=return-type -Werror=incompatible-pointer-types
            if [ "${SANITIZE:-0}" = 1 ]; then set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all; fi
            "${CC:-cc}" "$@" "$work/output.c" -o "$work/app"
            "$work/app"
        )
    done
    for change in 's/Some(list) => list/Some(list) => \&list/' 's/return false; },/true },/' \
        's/items\[0\].value == bytes\[n\]/let copy = items[0]; copy.value == items[0].value/'; do
        sed "$change" "$work/owned" > "$work/edit"
        if cmp -s "$work/owned" "$work/edit"; then exit 1; fi
        rc=0
        "$tool" < "$work/edit" > "$work/output.c" 2>"$work/error" || rc=$?
        test "$rc" = 1
        grep -q '^#error' "$work/output.c"
    done
    for change in 's/Some(list) => list/Some(list) => n/' 's/Some(list) => list/Some(_) => list/' \
        's/None => { return false; }/None => list/' 's/let items =/let items: Vec<Other> =/' \
        's/Some(list) => list/Some(list) => \&list/' 's/if items.len()/if list.len()/' \
        's/let items =/let items: Vec<u32> =/'; do
        sed "$change" "$work/input" > "$work/edit"
        if cmp -s "$work/input" "$work/edit"; then exit 1; fi
        rc=0
        "$tool" < "$work/edit" > "$work/output.c" 2>"$work/error" || rc=$?
        if [ "$rc" != 1 ] || ! grep -q '^#error' "$work/output.c"; then
            echo "Expected refusal for $change ($rc)" >&2
            exit 1
        fi
    done
done
echo 'Fresh optional rows passed both outcomes for Copy and owned elements and ten refusals.'
