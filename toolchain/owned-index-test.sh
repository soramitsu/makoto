#!/bin/sh
# Each iteration may consume one freshly allocated scalar record.
# Direct optional vectors and assignment propagate None before cleanup.
set -eu
seed=$1
checked=$2
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-owned-index.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Owned row projection failed (%s)\n' "$1" >&2; exit 1; }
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
cat > "$tmp/source" <<'MKT'
struct Row { n: usize, valid: bool }
struct Table { entries: Vec<Row> }
fn make(n: usize) -> Option<Table> uses alloc {
    let mut rows: Vec<Row> = vec_new();
    let room = vec_try_reserve(&mut rows, 2);
    if !room { return None; }
    vec_push(&mut rows, Row { n: n, valid: true });
    vec_push(&mut rows, Row { n: n + 1, valid: false });
    let a = rows[0].n;
    let b = rows[1].valid;
    if a != n || b { return None; }
    Some(Table { entries: rows })
}
fn read(table: &Table, i: usize) -> usize {
    let field = table.entries[i].n;
    field
}
fn extract(n: usize) -> Option<usize> uses alloc {
    let table = make(n)?;
    let last = table.entries[1].n;
    let ok = table.entries[0].valid;
    if !ok { return None; }
    let first = read(&table, 0);
    Some(first + last)
}
fn main() uses alloc {
    let result_number = match extract(4) { Some(value) => value, None => 0usize, };
    assert result_number == 9;
}
MKT
for tool in "$seed" "$checked"; do
    build "$tmp/source"
    "$tmp/out"
    reject 's/let a = rows/let copy = rows[0]; let a = rows/'
    reject 's/let last = table/let copy = table.entries[0]; let last = table/'
    reject 's/let field = table/let copy = table.entries[i]; let field = table/'
    reject 's/rows\[0\]\.n/rows[0].missing/'
    reject 's/entries\[1\]\.n/entries[1].missing/'
    reject 's/let a = rows/let a: bool = rows/'
    reject 's/let last = table/let last: bool = table/'
    reject 's/rows\[0\]\.n/rows[true].n/'
    reject 's/entries\[1\]\.n/entries[false].n/'
    trap_bad 's/rows\[0\]\.n/rows[2].n/'
    trap_bad 's/entries\[1\]\.n/entries[2].n/'
    trap_bad 's/read(\&table, 0)/read(\&table, 2)/'
done
printf 'Owned row scalar projections, bounds and refusal checks passed.\n'
