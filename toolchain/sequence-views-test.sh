#!/bin/sh
# Ghost views must keep their element type, and updates must not alias the argument.
set -eu
seed=$1
checked=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-sequence-views.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Sequence model test failed (%s)\n' "$1" >&2; exit 1; }
build() {
    "$1" < "$2" > "$work/app.c" || fail "$2"
    set -- -std=c11 -Werror=return-type -Werror=incompatible-pointer-types -O0
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" "$work/app.c" -o "$work/app"
}
mutate() {
    sed "$2" "$work/$1" > "$work/bad"
    if cmp -s "$work/$1" "$work/bad"; then fail "absent $2"; fi
}
reject() {
    mutate "$1" "$2"
    rc=0
    "$checked" < "$work/bad" > "$work/bad.c" 2> "$work/error" || rc=$?
    [ "$rc" = 1 ] || fail "$2"
    grep -q '^#error Makoto translation failed' "$work/bad.c" || fail "partial translation $2"
}
trap_case() {
    mutate "$1" "$2"
    build "$checked" "$work/bad"
    rc=0
    "$work/app" > "$work/out" 2> "$work/error" || rc=$?
    [ "$rc" = 101 ] || fail "$2"
}
cat > "$work/rows" <<'MKT'
mod data;
mod api;
use data::Row;
fn main() uses alloc {
    let mut rows: Vec<Row> = vec_new();
    let first = vec_try_reserve(&mut rows, 1);
    if !first { return; }
    vec_push(&mut rows, Row { v: 3 });
    let second = vec_try_reserve(&mut rows, 1);
    if !second { return; }
    vec_push(&mut rows, Row { v: 5 });
    let ok = api::fits_pair(&rows, 3);
    assert ok;
    let other = api::fits_pair(&rows, 4);
    assert !other;
}
#file data
pub fn id() -> usize { 1 }
#file api
pub fn fits_pair(rows: &[data::Row], n: usize) -> bool {
    rows.len() == 2 && rows[0].v == n && rows[1].v == 5
}
#spec data
#[derive(Copy)] pub struct Row { pub v: usize }
#[derive(Copy)] pub struct Other { pub v: usize }
pub struct Owner { pub v: usize }
pub fn id() -> usize ensures result == 1;
#spec api
spec fn fits(rows: Seq<data::Row>, n: usize) -> bool {
    rows.len() == 2 && rows[0].v == n && rows[1].v == 5
}
pub fn fits_pair(rows: &[data::Row], n: usize) -> bool
    ensures result == fits(rows, n);
MKT
sed -e 's/rows: &[[]/rows: \&mut [/' -e 's/(&rows,/(\&mut rows,/g' "$work/rows" > "$work/mutable"
cat > "$work/numbers" <<'MKT'
mod api;
fn main() {
    let xs = [-2i64, 3i64];
    let ok = api::neg(&xs);
    assert ok;
}
#file api
pub fn neg(xs: &[i64]) -> bool {
    xs.len() == 2 && xs[0] < 0 && xs[1] > 0
}
#spec api
spec fn negative(xs: Seq<i64>) -> bool { xs.len() == 2 && xs[0] < 0 && xs[1] > 0 }
pub fn neg(xs: &[i64]) -> bool
    ensures result == negative(xs);
MKT
cat > "$work/updates" <<'MKT'
mod api;
fn main() {
    let keys = [5usize, 7usize];
    let ok = api::test(&keys, 8);
    assert ok;
    assert keys[1] == 7;
}
#file api
pub fn test(keys: &[usize], x: usize) -> bool {
    keys.len() == 2 && keys[0] == 5 && keys[1] == 7
}
#spec api
spec fn last(xs: Seq<usize>) -> usize {
    if xs.len() == 2 { xs[1] } else { 0 }
}
spec fn changed(xs: Seq<usize>, i: int, x: usize) -> bool {
    xs.len() == 2 && i == 1 && xs[0] == 5 && xs[1] == 7
        && xs.update(i, x).len() == xs.len()
        && xs.update(i, x)[i] == x
        && xs.update(i, x)[0] == 5
        && last(xs.update(i, x)) == x
        && xs[1] == 7
}
pub fn test(keys: &[usize], x: usize) -> bool
    ensures result == changed(keys, 1, x);
MKT
for tool in "$seed" "$checked"; do
    for name in rows mutable numbers updates; do
        build "$tool" "$work/$name"
        "$work/app"
    done
done
for change in 's/Seq<data::Row>/Seq<data::Other>/' 's/Seq<data::Row>/Seq<data::Owner>/' \
    's/Seq<data::Row>/Seq<missing::Row>/' 's/Seq<data::Row>/Seq<data::Row, usize>/' \
    's/fits(rows, n)/fits(n, n)/' 's/fits(rows, n)/fits(rows[0], n)/' \
    's/rows: &[[]data::Row]/rows: Seq<data::Row>/' \
    's/spec fn fits(rows: Seq<data::Row>/spec fn fits(rows: \&[data::Row]/'; do
    reject rows "$change"
done
reject numbers 's/Seq<i64>/Seq<usize>/'
for change in 's/update(i, x)/update(i)/' 's/update(i, x)/update(true, x)/' \
    's/update(i, x)/update(i, true)/' 's/update(i, x)/update(i, x, 4)/' \
    's/update(i, x)/update(i, 7u8)/' 's/update(i, x)/update(i, )/'; do
    reject updates "$change"
done
trap_case rows 's/ensures result == fits/ensures result != fits/'
trap_case mutable 's/ensures result == fits/ensures result != fits/'
trap_case numbers 's/ensures result == negative/ensures result != negative/'
trap_case updates 's/update(i, x)/update(2, x)/'
trap_case updates 's/update(i, x)/update(-1, x)/'
trap_case updates 's/last(xs.update(i, x)) == x/last(xs.update(i, x)) == 7/'
echo 'Record and signed sequence views and functional updates passed, including 15 refusals and six traps.'
