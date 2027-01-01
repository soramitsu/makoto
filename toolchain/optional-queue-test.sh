#!/bin/sh
# Exercise nested owners across success, failed propagation, replacement
# using a shared view of the old value, removal and ordinary cleanup.
set -eu
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-optional-queue.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
ulimit -c 0
test "$#" -gt 0
cat > "$tmp/rows" <<'MKT'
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
cat > "$tmp/proposals" <<'MKT'
mod nested;
fn main() {}
#file nested
pub fn packed(ok: bool) -> Option<Vec<Vec<u8>>> {
    let mut table: Vec<Vec<u8>> = vec_new();
    if !ok { return None; }
    Some(table)
}
pub fn split(text: &[u8]) -> Option<Vec<Vec<u8>>> {
    let rows: Vec<Vec<u8>> = vec_new();
    Some(rows)
}
#spec nested
pub fn packed(ok: bool) -> Option<Vec<Vec<u8>>>
    uses alloc
    ensures match result { Some(rows) => ok && rows.len() == 0, None => !ok, };
example packed(true) admits Some([]);
example packed(true) forbids Some([[1,2],[3]]);
example packed(false) admits None;
pub fn split(text: &[u8]) -> Option<Vec<Vec<u8>>>
    uses alloc
    ensures match result { Some(parts) => parts.len() <= text.len(), None => true, };
example split(b"") == Some([]);
example split(b"ab") == Some([[0,255],[65]]);
example split(b"x") == None;
example split(b"") != Some([[]]);
example split(b"x") != Some([[1],[2]]);
MKT
build() {
    "$tool" < "$1" > "$tmp/code.c"
    "${CC:-cc}" -std=c11 -Werror=return-type -Werror=incompatible-pointer-types "$2" "$tmp/code.c" -o "$tmp/run"
}
reject() {
    sed "$2" "$tmp/$1" > "$tmp/bad"
    if cmp -s "$tmp/$1" "$tmp/bad" || "$tool" < "$tmp/bad" > "$tmp/rejected.c" 2> "$tmp/err";then
        echo "Invalid optional table accepted for $2" >&2
        exit 1
    fi
}
trap_edit() {
    sed "$2" "$tmp/$1" > "$tmp/bad"
    build "$tmp/bad" "$3"
    rc=0
    "$tmp/run" > "$tmp/out" 2>&1 || rc=$?
    if test "$rc" != 101;then echo "Missing table trap for $2" >&2;exit 1;fi
}
for tool do
    build "$tmp/rows" -UMAKOTO_TEST
    "$tmp/run"
    reject rows 's/Option<Vec<Vec<u8>>> uses/Option<Vec<Vec<u32>>> uses/'
    reject rows 's/Option<Vec<Vec<u8>>> uses/Option<Vec<Vec<u8>> uses/'
    reject rows 's/Some(table)/Some(row)/'
    reject rows 's/let mut level/let level/'
    reject rows 's/let mut level = pack(true)?;/let mut level = pack(true)?; let copy: Vec<Vec<u8>> = level;/'
    reject rows 's/rebuild(\&level, ok)?/rebuild(\&level, ok)/'
    reject rows 's/let item = vec_remove/let item: u8 = vec_remove/'
    reject rows 's/let pending: Option<Vec<Vec<u8>>> =/let _ =/'
    reject rows 's/let mut level = pack(true)?;/let mut level = pending?;/'
    reject rows 's/items\[0\].len()/items[0].len(1)/'
    trap_edit rows 's/items\[0\].len()/items[1].len()/' -UMAKOTO_TEST
    trap_edit rows 's/vec_remove(\&mut level, 0)/vec_remove(\&mut level, 1)/' -UMAKOTO_TEST
done
# The last executable is the checked compiler.
build "$tmp/proposals" -DMAKOTO_TEST
test "$(grep -c '^m_bool admitted=1;' "$tmp/code.c")" = 8
"$tmp/run"
reject proposals 's/\[\[1,2\],\[3\]\]/[[1,2],[256]]/'
trap_edit proposals 's/forbids Some/admits Some/' -DMAKOTO_TEST
trap_edit proposals 's/rows.len() == 0/rows.len() != 0/' -DMAKOTO_TEST
reject proposals 's/0,255/0,256/'
reject proposals 's/0,255/0,true/'
reject proposals 's/\[\[1\],\[2\]\]/[1,2]/'
trap_edit proposals 's/!= Some/== Some/' -DMAKOTO_TEST
trap_edit proposals 's/parts.len() <= text.len()/parts.len() < text.len()/' -DMAKOTO_TEST
echo 'Checked eight optional byte table proposals, fourteen rejections, two bounds traps and four false proposals.'
