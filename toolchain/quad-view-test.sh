#!/bin/sh
set -eu
seed=$1
checked=$2
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-quad-view.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Four-word row failed (%s)\n' "$1" >&2; exit 1; }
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
trap_bad() {
    mutate "$1"
    build "$tmp/bad"
    rc=0
    "$tmp/out" > "$tmp/log" 2>&1 || rc=$?
    [ "$rc" = 101 ] || fail "status $rc for $1"
    grep -q 'Makoto runtime check failed' "$tmp/log" || fail "runtime diagnostic $1"
}
# Lending a vector of four-word rows must retain ownership in its caller.
# A row bound by value has independent backing for all four elements.
cat > "$tmp/source" <<'MKT'
fn read(rows: &[[usize; 4]], i: usize, j: usize) -> usize {
    let row = rows[i];
    row[j]
}
fn total(rows: &[[usize; 4]]) -> usize {
    let mut sum = 0usize;
    for i in 0usize..rows.len() {
        let x = read(&rows,i,3);
        let y = rows[i][2];
        sum += x + y;
    }
    sum
}
fn independent(rows: &[[usize;4]]) -> bool {
    let mut row: [usize;4] = rows[0];
    row[3] = 99;
    rows[0][3] == 700 && row[3] == 99
}
fn visit(rows: &[[usize;4]], i: usize) -> usize {
    rows[i][3]
}
fn load() -> Option<Vec<[usize;4]>> uses alloc {
    let mut values: Vec<[usize;4]> = vec_new();
    if !vec_try_reserve(&mut values,1) { return None; }
    vec_push(&mut values,[11usize, 12usize, 123usize, 456usize]);
    Some(values)
}
fn fourth() -> Option<usize> uses alloc {
    let values = load()?;
    let mut saved = values[0];
    saved[3] = 13;
    assert values[0][3] == 456 && saved[3] == 13;
    let n = visit(&values,0);
    Some(n)
}
fn main() uses alloc {
    let mut table: Vec<[usize;4]> = vec_new();
    assert total(&table) == 0;
    if !vec_try_reserve(&mut table,2) { assert false; }
    vec_push(&mut table,[10usize, 20usize, 4usize, 700usize]);
    vec_push(&mut table,[22usize, 30usize, 5usize, 600usize]);
    let snapshot: [usize;4] = table[1];
    table[1][2] = 99;
    assert snapshot[2] == 5 && snapshot[3] == 600;
    table[1][2] = 5;
    assert independent(&table);
    assert total(&table) == 1309;
    assert read(&table,1,3) == 600;
    assert visit(&table,1) == 600;
    assert fourth() == Some(456usize);
}
MKT
for tool in "$seed" "$checked"; do
    build "$tmp/source"
    "$tmp/out"
    reject 's/\&\[\[usize; 4\]\]/\&[[usize; 3]]/'
    reject 's/\&\[\[usize; 4\]\]/\&[[u64; 4]]/'
    reject 's/\&\[\[usize; 4\]\]/\&mut [[usize; 4]]/'
    reject 's/fn read(rows: \&\[\[usize; 4\]\]/fn read(rows: \&[[usize; 2]]/'
    reject 's/let row = rows\[i\]/let row: [usize;2] = rows[i]/'
    reject 's/let row = rows\[i\]/let row = rows[false]/'
    reject 's/let row = rows\[i\]/let borrowed = rows; let row = rows[i]/'
    reject 's/let y = rows\[i\]\[2\]/let y = rows[i][false]/'
    reject 's/row\[3\] = 99/rows[0][3] = 99/'
    reject 's/independent(\&table)/independent(\&mut table)/'
    reject 's/independent(\&table)/independent(table)/'
    reject 's/visit(\&table,1)/visit(\&table,table.len())/'
    reject 's/let n = visit/let alias = values; let n = visit/'
    reject 's/let mut saved = values\[0\]/let mut saved = values[false]/'
    reject 's/let mut saved = values\[0\]/let mut saved: [usize;2] = values[0]/'
    reject 's/snapshot: \[usize;4\]/snapshot: [u64;4]/'
    reject 's/snapshot: \[usize;4\]/snapshot: [usize;3]/'
    trap_bad 's/let mut saved = values\[0\]/let mut saved = values[1]/'
    trap_bad 's/let snapshot: \[usize;4\] = table\[1\]/let snapshot: [usize;4] = table[2]/'
    reject 's/let n = visit/let alias: \&[[usize;4]] = \&values; let n = visit/'
    trap_bad 's/read(\&table,1,3)/read(\&table,2,0)/'
    trap_bad 's/read(\&table,1,3)/read(\&table,1,4)/'
    trap_bad 's/visit(\&table,1)/visit(\&table,2)/'
    trap_bad 's/rows\[i\]\[3\]/rows[i][4]/'
done
cat > "$tmp/source" <<'MKT'
mod indices;
fn main() {}
#file indices
pub fn fourth(rows: &[[usize; 4]]) -> Option<usize> {
    if rows.len() == 0 { return None; }
    Some(rows[0][3])
}
#spec indices
pub fn fourth(rows: &[[usize; 4]]) -> Option<usize>
    ensures match result { Some(n) => rows.len() > 0 && n == rows[0][3], None => rows.len() == 0, };
example fourth([[1, 2, 3, 300],[9, 10, 11, 12]]) admits Some(300);
example fourth([[1, 2, 3, 300],[9, 10, 11, 12]]) forbids Some(301);
example fourth([]) admits None;
MKT
"$checked" < "$tmp/source" > "$tmp/out.c"
[ "$(grep -c '^m_bool admitted=1;' "$tmp/out.c")" = 3 ] || fail 'proposal count'
"${CC:-cc}" -std=c11 -O0 -DMAKOTO_TEST -DMAKOTO_REQUIRE_ALL_EXAMPLES "$tmp/out.c" -o "$tmp/out"
"$tmp/out"
reject 's/\[1, 2, 3, 300\]/[1,2]/'
reject 's/\[1, 2, 3, 300\]/[1,2,3,4,5]/'
reject 's/\[1, 2, 3, 300\]/[1,2,3,true]/'
reject 's/\[1, 2, 3, 300\]/300/'
mutate 's/forbids Some(301)/admits Some(301)/'
"$checked" < "$tmp/bad" > "$tmp/out.c"
"${CC:-cc}" -std=c11 -O0 -DMAKOTO_TEST -DMAKOTO_REQUIRE_ALL_EXAMPLES "$tmp/out.c" -o "$tmp/out"
rc=0
"$tmp/out" > "$tmp/log" 2>&1 || rc=$?
[ "$rc" = 101 ] && grep -q 'Makoto runtime check failed' "$tmp/log" || fail 'false proposal'
echo 'Owned and borrowed four-word rows passed copies, bounds, 22 refusals and inverted example checks.'
