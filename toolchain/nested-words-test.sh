#!/bin/sh
# A record owns both byte and word rows. Moving a row empties its source.
# Scalar reads check both indices against the appropriate vector length.
set -eu
seed=$1
checked=$2
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-nested-words.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Nested word vectors failed (%s)\n' "$1" >&2; exit 1; }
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
struct Table { values: Vec<Vec<u8>>, children: Vec<Vec<usize>>, order: Vec<usize> }
fn table() -> Table uses alloc
    ensures result.children.len() == 0 && result.values.len() == 0
{
    Table { values: vec_new(), children: vec_new(), order: vec_new() }
}
fn add(t: &mut Table, n: usize) -> bool uses alloc
    ensures result ==> t.children.len() > 0 && t.children.len() == t.values.len()
{
    let mut text: Vec<u8> = vec_new();
    let mut row: Vec<usize> = vec_new();
    if !vec_try_reserve(&mut text, 1) { return false; }
    if !vec_try_reserve(&mut row, 2) { return false; }
    vec_push(&mut text, 97u8);
    vec_push(&mut row, n);
    vec_push(&mut row, n + 1);
    let a = vec_try_reserve(&mut t.values, 1);
    let b = vec_try_reserve(&mut t.children, 1);
    if !a || !b { return false; }
    vec_push(&mut t.values, text);
    vec_push(&mut t.children, row);
    true
}
fn count(t: &Table, i: usize) -> usize {
    t.children[i].len()
}
fn read(t: &Table, i: usize, j: usize) -> usize {
    let child = t.children[i][j];
    child
}
fn valid(t: &Table, i: usize) -> bool {
    t.values[i].len() == 1 && t.values[i][0] == 97
}
fn main() uses alloc {
    let mut t = table();
    let a = add(&mut t, 256);
    let b = add(&mut t, 91);
    assert a && b;
    assert count(&t, 0) == 2 && count(&t, 1) == 2;
    assert read(&t, 0, 1) == 257;
    assert read(&t, 1, 0) == 91;
    assert valid(&t, 1);
}
MKT
for tool in "$seed" "$checked"; do
    build "$tmp/source"
    "$tmp/out"
    reject 's/^struct Table/#[derive(Copy)] struct Table/'
    reject 's/Vec<Vec<usize>>/Vec<Vec<u64>>/'
    reject 's/vec_push(\&mut t.children, row)/vec_push(\&mut t.children, n)/'
    reject 's/vec_push(\&mut t.children, row)/vec_push(\&t.children, row)/'
    reject 's/vec_push(\&mut t.children, row);/& let stale = row.len();/'
    reject 's/vec_push(\&mut t.children, row);/& &/'
    reject 's/vec_push(\&mut t.children, row);/for j in 0usize..2usize { & }/'
    reject 's/vec_push(\&mut t.children, row)/vec_push(\&mut t.children, text)/'
    reject 's/let child =/let child: u8 =/'
    reject 's/let child = t.children\[i\]\[j\]/let copied = t.children[i]; &/'
    reject 's/let child = t.children/let copied = t.children; let child = t.children/'
    reject 's/t.children\[i\]\[j\]/t.children[i][true]/'
    reject 's/t.values\[i\]\[0\]/t.values[false][0]/'
    trap_bad 's/read(\&t, 0, 1)/read(\&t, 2, 1)/'
    trap_bad 's/read(\&t, 0, 1)/read(\&t, 0, 2)/'
    trap_bad 's/valid(\&t, 1)/valid(\&t, 2)/'
    trap_bad 's/t.values\[i\]\[0\]/t.values[i][1]/'
done
cat > "$tmp/source" <<'MKT'
mod rows;
fn main() {}
#file rows
pub fn head(t: &Table) -> usize { t.children[0][0] }
#spec rows
pub struct Table { children: Vec<Vec<usize>> }
pub fn head(t: &Table) -> usize
    requires t.children.len() > 0 && t.children[0].len() > 0
    ensures result == t.children[0][0];
example head(Table { children: [[307], [], [1, 2]] }) admits 307;
example head(Table { children: [[307], [], [1, 2]] }) forbids 306;
MKT
"$checked" < "$tmp/source" > "$tmp/out.c"
[ "$(grep -c '^m_bool admitted=1;' "$tmp/out.c")" = 2 ] || fail 'proposal count'
"${CC:-cc}" -std=c11 -O0 -DMAKOTO_TEST "$tmp/out.c" -o "$tmp/out"
"$tmp/out"
reject 's/\[307\]/[true]/'
reject 's/\[307\]/307/'
reject 's/\[307\]/[unknown]/'
mutate 's/forbids 306/admits 306/'
"$checked" < "$tmp/bad" > "$tmp/out.c"
"${CC:-cc}" -std=c11 -O0 -DMAKOTO_TEST "$tmp/out.c" -o "$tmp/out"
rc=0
"$tmp/out" > "$tmp/log" 2>&1 || rc=$?
[ "$rc" = 101 ] && grep -q 'Makoto runtime check failed' "$tmp/log" || fail 'false proposal'
printf 'Nested word vector fields, row moves, bounds and refusal checks passed.\n'

