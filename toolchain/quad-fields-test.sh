#!/bin/sh
# A record owns its four-word rows. A copied row and the saved state survive writes.
set -eu
test "$#" -gt 0
ulimit -c 0
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-quad-fields.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$work/input" <<'MKT'
mod rows;
use rows::Store;
fn main() uses alloc {
    let mut store = rows::empty();
    let made = rows::build(&mut store, 27);
    assert made;
    let seen = rows::inspect(&store, 0);
    assert seen == 29;
    let updated = rows::replace(&mut store, 0, 2, 31);
    assert updated == 29;
    let now = rows::inspect(&store, 0);
    assert now == 31;
    let again = rows::build(&mut store, 1);
    assert again;
    let more = rows::inspect(&store, 1);
    assert more == 3;
    let unchanged = rows::inspect(&store, 0);
    assert unchanged == 31;
}
#file rows
pub fn empty() -> Store {
    Store { data: vec_new() }
}
pub fn build(store: &mut Store, n: usize) -> bool {
    let room = vec_try_reserve(&mut store.data, 1);
    if !room { return false; }
    vec_push(&mut store.data, [n, n+1, n+2, n+3]);
    true
}
pub fn inspect(store: &Store, i: usize) -> usize {
    let row: [usize;4] = store.data[i];
    assert row[2] == store.data[i][2];
    row[2]
}
pub fn replace(store: &mut Store, i: usize, j: usize, x: usize) -> usize {
    let row = store.data[i];
    store.data[i][j] = x;
    row[j]
}
#spec rows
pub struct Store { data: Vec<[usize;4]> }
pub fn empty() -> Store uses alloc ensures result.data.len() == 0;
pub fn build(store: &mut Store, n: usize) -> bool uses alloc ensures result ==> store.data.len() > 0 && store != old(store);
pub fn inspect(store: &Store, i: usize) -> usize ensures result == store.data[i][2];
pub fn replace(store: &mut Store, i: usize, j: usize, x: usize) -> usize ensures store.data[i][j] == x ensures result != x ==> store != old(store);
MKT
build() {
    "$tool" < "$1" > "$work/code.c"
    set -- -std=c11 -O0 -Werror=return-type -Werror=incompatible-pointer-types
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" "$work/code.c" -o "$work/app"
}
edit() {
    sed "$1" "$work/input" > "$work/bad"
    if cmp -s "$work/input" "$work/bad"; then echo "Edit missing $1" >&2; exit 1; fi
}
for tool do
    build "$work/input"
    "$work/app"
    for change in 's/^pub struct Store/#[derive(Copy)] pub struct Store/' \
        's/data: Vec<\[usize;4\]>/data: Vec<[usize;3]>/' \
        's/data: Vec<\[usize;4\]>/data: Vec<[u64;4]>/' \
        's/data: vec_new()/data: vec_new(1)/' \
        's/data: vec_new()/data: []/' \
        's/let mut store/let store/' \
        's/let room =/let leaked = store.data; let room =/' \
        's/vec_push(\&mut store.data/vec_push(\&store.data/' \
        's/vec_try_reserve(\&mut store.data/vec_try_reserve(\&store.data/' \
        's/n+2, n+3/n+2/' \
        's/n+2, n+3/n+2, n+3, n+4/' \
        's/n+2, n+3/n+2, true/' \
        's/let row: \[usize;4\]/let row: [usize;3]/' \
        's/let row: \[usize;4\]/let row: [u64;4]/' \
        's/let row = store.data\[i\]/let row = store.data[true]/' \
        's/store.data\[i\]\[2\]/store.data[i][true]/' \
        's/store.data\[i\]\[2\]/store.data[i][2][0]/' \
        's/store.data\[i\]\[j\] = x/store.data[true][j] = x/' \
        's/store.data\[i\]\[j\] = x/store.data[i][false] = x/' \
        's/store.data\[i\]\[j\] = x/store.data[i][j] = true/' \
        's/store.data\[i\]\[j\] = x/store.data[i][j] = 1u64/' \
        's/store.data\[i\]\[j\] = x/store.data[i] = x/' \
        's/replace(store: \&mut Store/replace(store: \&Store/;s/rows::replace(\&mut store/rows::replace(\&store/' \
        's/let seen =/let illegal = store.data.len(); let seen =/'; do
        edit "$change"
        rc=0
        "$tool" < "$work/bad" > "$work/output.c" 2>"$work/log" || rc=$?
        if [ "$rc" != 1 ] || ! grep -q '^#error Makoto translation failed' "$work/output.c"; then
            echo "Expected rejection for $change ($rc)" >&2
            exit 1
        fi
    done
    for change in 's/store.data\[i\]\[j\] = x/store.data[i][j] = x + 1/' \
        's/store.data\[i\]\[j\] = x/store.data[i][j] = x + 0 - 32/' \
        's/rows::replace(\&mut store, 0, 2/rows::replace(\&mut store, 0, 4/' \
        's/rows::replace(\&mut store, 0, 2/rows::replace(\&mut store, 1, 2/' \
        's/rows::inspect(\&store, 1)/rows::inspect(\&store, 2)/' \
        's/== store.data\[i\]\[2\]/== store.data[i][4]/' \
        's/== store.data\[i\]\[2\]/== store.data[i+1][2]/' \
        's/row\[j\]/row[4]/' \
        's/assert updated == 29/assert updated == 31/' \
        's/assert unchanged == 31/assert unchanged == 29/'; do
        edit "$change"
        build "$work/bad"
        rc=0
        "$work/app" > "$work/out" 2>"$work/err" || rc=$?
        if [ "$rc" != 101 ] || ! grep -q 'Makoto runtime check failed' "$work/err"; then
            echo "Expected fault for $change ($rc)" >&2
            exit 1
        fi
    done
done
echo 'quad-fields-test passed with 24 refusals and ten traps.'
