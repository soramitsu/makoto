#!/bin/sh
# A call can use distinct children of the same record, including a
# non-Copy vector of scalar records and its sibling byte buffer.
set -eu
ulimit -c 0
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-nested-loans.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$tmp/source" <<'MKT'
mod rows;
fn append(s: &mut rows::Outer, n: usize) -> bool uses alloc {
    let entry = rows::Row { n:n };
    let ok = vec_try_reserve(&mut s.inner.rows, 1);
    if !ok { return false; }
    vec_push(&mut s.inner.rows, entry);
    true
}
fn main() uses alloc {
    let mut s = rows::Outer { inner: rows::Table { tags:vec_new(), rows:vec_new() } };
    let a = append(&mut s, 7);
    let b = append(&mut s, 11);
    assert a && b;
    let ok = rows::reverse(&s.inner.tags, &mut s.inner.rows);
    assert ok;
    assert rows::first(&s.inner.rows) == 11;
}
#file rows
pub fn paired(left: &[Row], right: &mut [Row]) -> bool {
    left.len() == right.len()
}
pub fn both(table: &Table, right: &mut [Row]) -> bool {
    table.rows.len() == right.len()
}
pub fn reverse(tags: &[u8], items: &mut [Row]) -> bool {
    if tags.len() != 0 || items.len() != 2 { return false; }
    slice_swap(&mut items, 0, 1);
    true
}
pub fn first(items: &[Row]) -> usize {
    if items.len() == 0 { return 0; }
    items[0].n
}
#spec rows
pub struct Row { pub n: usize }
pub struct Other { pub n: usize }
pub struct Table { pub tags: Vec<u8>, pub rows: Vec<Row> }
pub struct Outer { pub inner: Table }
pub fn reverse(tags: &[u8], items: &mut [Row]) -> bool;
pub fn first(items: &[Row]) -> usize;
pub fn paired(left: &[Row], right: &mut [Row]) -> bool;
pub fn both(table: &Table, right: &mut [Row]) -> bool;
MKT
edit() {
    sed "$1" "$tmp/source" > "$tmp/input"
    if cmp -s "$tmp/source" "$tmp/input"; then exit 1; fi
}
reject() {
    edit "$1"
    rc=0
    "$tool" < "$tmp/input" > "$tmp/input.c" 2> "$tmp/log" || rc=$?
    if [ "$rc" != 1 ] || ! grep -q 'unsupported or invalid' "$tmp/log"; then
        echo "Expected refusal for $1" >&2
        cat "$tmp/log" >&2
        exit 1
    fi
}
run() {
    "$tool" < "$tmp/input" > "$tmp/input.c"
    set -- "$1" -std=c11 -Werror=return-type -Werror=incompatible-pointer-types
    expected=$1
    shift
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" "$tmp/input.c" -o "$tmp/app"
    rc=0
    "$tmp/app" > "$tmp/log" 2>&1 || rc=$?
    if [ "$rc" != "$expected" ] || grep -Eq 'AddressSanitizer|runtime error:' "$tmp/log"; then
        cat "$tmp/log" >&2
        exit 1
    fi
}
test "$#" -gt 0
for tool do
    cp "$tmp/source" "$tmp/input"
    run 0
    reject 's/reverse(\&s.inner.tags/paired(\&s.inner.rows/'
    reject 's/reverse(\&s.inner.tags/both(\&s.inner/'
    reject 's/\&mut rows::Outer/\&rows::Outer/'
    reject 's/\&mut s.inner.rows, 1/\&s.inner.rows, 1/'
    reject 's/\&mut s.inner.rows, entry/\&s.inner.rows, entry/'
    reject 's/\&mut s.inner.rows);/\&s.inner.rows);/'
    reject 's/first(\&s.inner/first(\&mut s.inner/'
    reject 's/pub inner: Table/inner: Table/'
    reject 's/pub rows: Vec/rows: Vec/'
    reject 's/rows::Row { n:n }/rows::Other { n:n }/'
    reject 's/rows:vec_new()/rows:vec_new(1)/'
    reject 's/\&mut s.inner.rows, 1/\&mut s.inner.rows, true/'
    edit 's/ == 11;/ == 7;/'
    run 101
done
echo 'Nested vector loans passed the swap, twelve refusals and one trap per compiler.'
