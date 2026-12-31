#!/bin/sh
# Borrow one immutable row without moving the nested vector.
set -eu
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-queue-row-view.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
ulimit -c 0
test "$#" -gt 0
cat > "$tmp/input" <<'MKT'
mod nested;
use nested::extract;
fn main() -> u8 uses alloc {
    let hit = extract(true);
    match hit {
        Some(v) => {
            if v.len() != 1 || v[0] != 41 { return 1; }
        }
        None => { return 2; }
    }
    let miss = extract(false);
    match miss {
        Some(_) => { return 3; }
        None => {}
    }
    0
}
#file nested
fn inspect(bytes: &[u8]) -> bool { bytes.len() == 1 && bytes[0] == 41 }
fn pack(ok: bool) -> Option<Vec<Vec<u8>>> uses alloc {
    let mut table: Vec<Vec<u8>> = vec_new();
    let ready = vec_try_reserve(&mut table, 1);
    if !ready { return None; }
    let mut row: Vec<u8> = vec_new();
    let room = vec_try_reserve(&mut row, 1);
    if !room { return None; }
    vec_push(&mut row, 41);
    vec_push(&mut table, row);
    if !ok { return None; }
    Some(table)
}
fn rebuild(items: &[Vec<u8>], ok: bool) -> Option<Vec<Vec<u8> >> uses alloc {
    if items.len() != 1 || items[0].len() != 1 { return None; }
    pack(ok)
}
pub fn extract(ok: bool) -> Option<Vec<u8>> {
    let pending: Option<Vec<Vec<u8>>> = pack(true);
    let original = pack(true)?;
    let size = original[0].len();
    if size != 1 || !inspect(&original[0]) { return None; }
    let mut level = pack(true)?;
    level = rebuild(&level, ok)?;
    let item = vec_remove(&mut level, 0);
    Some(item)
}
#spec nested
pub fn extract(ok: bool) -> Option<Vec<u8>>
    uses alloc
    ensures match result { Some(item) => ok && item.len() == 1, None => true, };
MKT
build() {
    "$tool" < "$1" > "$tmp/code.c"
    "${CC:-cc}" -std=c11 -Werror=return-type -Werror=incompatible-pointer-types "$tmp/code.c" -o "$tmp/run"
}
for tool do
    build "$tmp/input"
    "$tmp/run"
    for edit in 's/let original =/let mut original =/' \
        's/inspect(\&original/inspect(\&mut original/' \
        's/inspect(\&original/inspect(original/' \
        's/let size =/let size: u8 =/' \
        's/original\[0\].len()/original[0].len(1)/' \
        's/original\[0\].len()/original[0].size()/'; do
        sed "$edit" "$tmp/input" > "$tmp/bad"
        if cmp -s "$tmp/input" "$tmp/bad" || "$tool" < "$tmp/bad" > "$tmp/rejected.c" 2> "$tmp/err";then
            echo "Invalid queue row read accepted for $edit" >&2
            exit 1
        fi
    done
    for edit in 's/original\[0\].len()/original[1].len()/' 's/inspect(\&original\[0\])/inspect(\&original[1])/'; do
        sed "$edit" "$tmp/input" > "$tmp/bad"
        build "$tmp/bad"
        rc=0
        "$tmp/run" > "$tmp/out" 2>&1 || rc=$?
        if test "$rc" != 101;then echo "Missing row bounds trap for $edit" >&2;exit 1;fi
    done
done
echo 'Borrowed an immutable row and checked inferred length, six refusals and two bounds traps.'
