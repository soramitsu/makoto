#!/bin/sh
# Each iteration may consume one freshly allocated scalar record.
# Direct optional vectors and assignment propagate None before cleanup.
set -eu
seed=$1
checked=$2
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-owned-row-views.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Owned row views failed (%s)\n' "$1" >&2; exit 1; }
build() {
    "$tool" < "$1" > "$tmp/out.c" || fail "$1"
    set -- -std=c11 -O0 -Werror=return-type -Werror=incompatible-pointer-types
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" "$tmp/out.c" -o "$tmp/out"
}
mutate() {
    sed "$1" "$tmp/source" > "$tmp/bad"
    if cmp -s "$tmp/source" "$tmp/bad"; then fail "missing $1"; fi
}
reject() {
    mutate "$1"
    rc=0
    "$tool" < "$tmp/bad" > "$tmp/bad.c" 2> "$tmp/error" || rc=$?
    [ "$rc" = 1 ] || fail "accepted $1"
    grep -q 'unsupported or invalid' "$tmp/error" || fail "diagnostic $1"
}
cat > "$tmp/runtime" <<'MKT'
mod __rows;
fn first(table: &__rows::Table) -> usize {
    __rows::read(&table.tags, &table.rows)
}
fn make(n: usize) -> Option<__rows::Table> uses alloc {
    __rows::validate(n)?;
    let mut tags: Vec<u8> = vec_new();
    let mut rows: Vec<__rows::Row> = vec_new();
    if !vec_try_reserve(&mut tags, 1) { return None; }
    if !vec_try_reserve(&mut rows, 2) { return None; }
    vec_push(&mut tags, 1u8);
    vec_push(&mut rows, __rows::Row { n: 9 });
    vec_push(&mut rows, __rows::Row { n: n });
    let extra: Vec<__rows::Row> = vec_new();
    if !__rows::compare(&extra, &mut rows) { return None; }
    let done = __rows::reverse(&tags, &mut rows);
    if done { return Some(__rows::Table { tags: tags, rows: rows }); }
    None
}
fn extract(n: usize) -> Option<usize> uses alloc {
    let table = make(n)?;
    let result_value = first(&table);
    Some(result_value)
}
fn present(n: usize) -> bool uses alloc {
    match make(n) {
        None => { return false; },
        Some(_) => {},
    }
    true
}
fn main() uses alloc {
    assert present(1) && !present(0);
    let x = match extract(3) { Some(value) => value, None => 0usize, };
    let y = match extract(0) { Some(value) => value, None => 0usize, };
    assert x == 3 && y == 0;
}
#file __rows
pub fn compare(left: &[Row], right: &mut [Row]) -> bool {
    left.len() != right.len()
}
pub fn validate(n: usize) -> Option<u64> {
    if n == 0 { return None; }
    Some(1u64)
}
pub fn read(tags: &[u8], rows: &[Row]) -> usize {
    if tags.len() == 0 || rows.len() == 0 { return 0; }
    rows[0].n
}
pub fn reverse(tags: &[u8], rows: &mut [Row]) -> bool {
    if tags.len() == 0 || rows.len() != 2 { return false; }
    slice_swap(&mut rows, 0, 1);
    true
}
#spec __rows
pub struct Row { pub n: usize }
pub struct Other { pub n: usize }
pub struct Table { pub tags: Vec<u8>, pub rows: Vec<Row> }
pub fn compare(left: &[Row], right: &mut [Row]) -> bool;
pub fn validate(n: usize) -> Option<u64>;
pub fn read(tags: &[u8], rows: &[Row]) -> usize;
pub fn reverse(tags: &[u8], rows: &mut [Row]) -> bool;
MKT
cat > "$tmp/proposed" <<'MKT'
mod rows;
fn main() {}
#file rows
pub fn build(doc: &[u8]) -> Option<Table> {
    let mut tags: Vec<u8> = vec_new();
    let mut rows: Vec<Row> = vec_new();
    let mut at = 0usize;
    while at < doc.len()
        decreases doc.len() - at
    {
        if doc[at] == 0 { return Some(Table { tags: tags, rows: rows }); }
        if !vec_try_reserve(&mut tags, 1) { return None; }
        vec_push(&mut tags, doc[at]);
        if !vec_try_reserve(&mut rows, 1) { return None; }
        vec_push(&mut rows, Row { n: at });
        at += 1;
    }
    None
}
#spec rows
pub struct Row { pub n: usize }
pub struct Other { pub n: usize }
pub struct Table { pub tags: Vec<u8>, pub rows: Vec<Row> }
pub fn build(doc: &[u8]) -> Option<Table> uses alloc
    ensures match result { Some(table) => table.rows.len() < doc.len(), None => true, };
example build(b"a") admits Some(Table { tags: [], rows: [] });
example build(b"ab") admits Some(Table { tags: [97], rows: [Row { n: 0 }] });
example build(b"a") forbids Some(Table { tags: [97], rows: [Row { n: 0 }] });
example build(b"") admits None;
MKT
for tool in "$seed" "$checked"; do
    cp "$tmp/runtime" "$tmp/source"
    build "$tmp/source"
    "$tmp/out"
    reject 's/reverse(\&tags, \&mut rows)/reverse(\&tags, \&rows)/'
    reject 's/read(\&table.tags, \&table.rows)/read(\&table.tags, \&mut table.rows)/'
    reject 's/let mut rows:/let rows:/'
    reject 's/Vec<__rows::Row>/Vec<__rows::Other>/'
    reject 's/Vec<__rows::Row>/Vec<__unknown::Row>/'
    reject 's/__rows::Row { n: 9 }/__rows::Other { n: 9 }/'
    reject 's/pub struct Row/struct Row/'
    reject 's/pub rows: Vec<Row>/rows: Vec<Row>/'
    reject 's/tags: tags, rows: rows/tags: tags, rows: tags/'
    reject 's/tags: tags, rows: rows/tags: tags, rows: rows, rows: rows/'
    reject 's/compare(\&extra, \&mut rows)/compare(\&rows, \&mut rows)/'
    reject 's/__rows::validate(n)?;/let invalid: bool = __rows::validate(n)?;/'
    reject 's/Some(_) => {}/Some(unused) => {}/'
    reject 's/Some(_) => {}/Some(_) => {}, Some(_) => {}/'
    cp "$tmp/proposed" "$tmp/source"
    "$tool" < "$tmp/source" > "$tmp/out.c"
    "${CC:-cc}" -std=c11 -O0 -Werror=return-type -Werror=incompatible-pointer-types -DMAKOTO_TEST "$tmp/out.c" -o "$tmp/out"
    "$tmp/out"
done
[ "$(grep -c '^m_bool admitted=1;' "$tmp/out.c")" = 4 ] || fail 'proposal count'
reject 's/\[Row { n: 0 }\]/[Other { n: 0 }]/'
reject 's/\[Row { n: 0 }\]/[Row { n: true }]/'
reject 's/\[Row { n: 0 }\]/[Row { bad: 0 }]/'
reject 's/\[Row { n: 0 }\]/[Row { n: doc.len() }]/'
mutate 's/forbids Some(Table/admits Some(Table/'
"$tool" < "$tmp/bad" > "$tmp/out.c"
"${CC:-cc}" -std=c11 -O0 -DMAKOTO_TEST "$tmp/out.c" -o "$tmp/out"
rc=0
"$tmp/out" > "$tmp/log" 2>&1 || rc=$?
[ "$rc" = 101 ] || fail "status $rc for false proposal"
grep -q 'Makoto runtime check failed' "$tmp/log" || fail 'runtime diagnostic'
printf 'Owned row slice arguments, optional field transfers and proposal checks passed.\n'
