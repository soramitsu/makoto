#!/bin/sh
# The lookup reads a field, then the selected path reads the whole
# record. Both errors must release the table and the still-live owner.
set -eu
test "$#" -gt 0
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-middle-argument.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$tmp/source" <<'MKT'
struct Table { at: usize }
struct Row { key: Vec<u8>, value: u8 }
fn get(table: &Table, key: &[u8]) -> Option<usize> uses io {
    print_str("g");
    if key.len() != 1 || key[0] == 0 { return None; }
    Some(table.at)
}
fn path(doc: &[u8], at: usize, row: &Row) -> Option<Vec<u8>> uses io,alloc {
    print_str("p");
    if at >= doc.len() || row.key.len() != 1 || row.key[0] != row.value { return None; }
    let mut out: Vec<u8> = vec_new();
    let room = vec_try_reserve(&mut out,1);
    if !room { return None; }
    vec_push(&mut out,doc[at]);
    Some(out)
}
fn sample(code: u8) -> Option<Row> uses alloc {
    let mut key: Vec<u8> = vec_new();
    let room = vec_try_reserve(&mut key,1);
    if !room { return None; }
    vec_push(&mut key,code);
    Some(Row { key:key, value:code })
}
fn choose(doc: &[u8], code: u8) -> Option<u8> uses io,alloc {
    let table = Table { at: 0 };
    let row = sample(code)?;
    let calls = path(&doc,get(&table,&row.key)?,&row)?;
    if calls.len() != 1 || row.key.len() != 1 || row.key[0] != code { return None; }
    Some(calls[0])
}
fn main() -> u8 uses io,alloc {
    if choose(b"A",0) != None { return 1; }
    if choose(b"",1) != None { return 2; }
    if choose(b"A",1) != Some(65) { return 3; }
    0
}
MKT
build() {
    "$tool" < "$1" > "$tmp/client.c"
    set -- -std=c11 -O0 -Werror=return-type -Werror=incompatible-pointer-types
    if [ "${SANITIZE:-0}" = 1 ]; then set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all; fi
    "${CC:-cc}" "$@" "$tmp/client.c" -o "$tmp/run"
}
reject() {
    sed "$1" "$tmp/source" > "$tmp/bad"
    if cmp -s "$tmp/source" "$tmp/bad"; then echo "Missing control for $1" >&2; exit 1; fi
    rc=0
    "$tool" < "$tmp/bad" > "$tmp/invalid.c" 2> "$tmp/reason" || rc=$?
    test "$rc" = 1 && grep -q 'unsupported or invalid' "$tmp/reason" || {
        echo "Expected refusal for $1" >&2; exit 1;
    }
}
for tool do
    build "$tmp/source"
    "$tmp/run" > "$tmp/trace"
    test "$(cat "$tmp/trace")" = ggpgp
    awk '
        / = f_[0-9]+_(get|path)\(/ {
            if (getline <= 0 || $0 !~ /^if\(!t[0-9_]+\.some\)\{$/) exit 1
            if (getline <= 0 || $0 !~ /^storage_[0-9]+\(&v_table,0\);$/) exit 1
            if (getline <= 0 || $0 !~ /^storage_[0-9]+\(&v_row,0\);$/) exit 1
            if (getline <= 0 || $0 != "return (m_opt_u8 ){0};}") exit 1
            checks++
        }
        END { if (checks != 2) exit 1 }
    ' "$tmp/client.c" || { echo 'Expected both owners released on each failure' >&2; exit 1; }
    reject 's/\&row.key)?/\&row.key)/'
    reject 's/\&row.key)?/\&row.key)??/'
    reject 's/\&row.key)?/\&row.key)? + 1/'
    reject 's/\&row.key)?/\&row.value)?/'
    reject 's/\&row.key)?/\&mut row.key)?/'
    reject 's/path(\&doc,get/path(\&mut doc,get/'
    reject 's/path(\&doc,get/path(\&doc[0..1],get/'
    reject 's/?,\&row)?/?,row)?/'
    reject 's/?,\&row)?/?,\&row)/'
    reject 's/?,\&row)?/?,\&row)??/'
    reject 's/?,\&row)?/?,\&mut row)?/'
    reject 's/?,\&row)?/?,\&table)?/'
    reject 's/?,\&row)?/?,\&row.key)?/'
    reject 's/?,\&row)?/?,\&row,\&row)?/'
    reject 's/get(\&table,\&row.key)?/sample(1)?/'
    reject '/^fn choose/s/uses io,alloc/uses alloc/'
done
echo 'Middle lookup passed three paths, both owner cleanups and 16 refusals.'
