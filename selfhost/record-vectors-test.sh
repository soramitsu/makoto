#!/bin/sh
set -eu
seed=$1
checked=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-record-vectors.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Record vectors check failed (%s)\n' "$1" >&2; exit 1; }
build() {
    "$1" < "$2" > "$work/test.c" || fail "$2"
    set -- -std=c11 -Werror=return-type -Werror=incompatible-pointer-types -O1
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" "$work/test.c" -o "$work/test"
}
mutate() {
    sed "$1" "$work/main.mkt" > "$work/bad.mkt"
    if cmp -s "$work/main.mkt" "$work/bad.mkt"; then fail "$1 absent"; fi
}
reject() {
    mutate "$1"
    for tool in "$seed" "$checked"; do
        rc=0
        "$tool" < "$work/bad.mkt" > "$work/bad.c" 2> "$work/err" || rc=$?
        [ "$rc" -eq 1 ] || fail "$tool $1"
    done
}
cat > "$work/main.mkt" <<'MKT'
#[derive(Copy)] struct Cell { n: usize, flag: bool }
#[derive(Copy)] struct Other { n: usize, flag: bool }
struct Table { rows: Vec<Cell> }
fn add(a: &mut Vec<Cell>, x: Cell) -> bool uses alloc {
    if !vec_try_reserve(&mut a, 1) { return false; }
    vec_push(&mut a, x);
    true
}
fn total(a: &[Cell]) -> usize {
    let mut i: usize = 0;
    let mut n: usize = 0;
    while i < a.len()
        invariant i <= a.len()
        decreases a.len() - i
    {
        let x = a[i];
        n += x.n;
        i += 1;
    }
    n
}
fn flip(a: &mut [Cell])
    requires a.len() >= 2
    ensures a.len() == old(a).len()
{
    let x = a[1];
    let y = a[0];
    a[1] = y;
    a[0] = x;
    assert total(&a) == 10;
}
fn touch(a: &mut [Cell], b: &[Cell]) { a[0] = b[0]; }
fn main() uses alloc {
    let mut cells: Vec<Cell> = vec_new();
    let mut extra: Vec<Cell> = vec_new();
    assert total(&cells[0..0]) == 0;
    assert !vec_try_reserve(&mut cells, usize::MAX);
    assert add(&mut cells, Cell { n: 9, flag: false });
    assert add(&mut cells, Cell { n: 1, flag: true });
    assert add(&mut extra, Cell { n: 3, flag: false });
    assert total(&cells) == 10;
    flip(&mut cells[0..2]);
    let first = cells[0];
    assert first.n == 1 && first.flag;
    touch(&mut cells, &extra);
    assert total(&cells[0..1]) == 3;
    assert total(&cells) == 12;
    let table = Table { rows: cells };
    assert table.rows.len() == 2 && table.rows[0].n == 3;
    let last = table.rows[1];
    assert last.n == 9;
}
MKT
trap_case() {
    mutate "$1"
    build "$tool" "$work/bad.mkt"
    code=0
    "$work/test" </dev/null > "$work/log" 2>&1 || code=$?
    [ "$code" = 101 ] || fail "$1 status $code"
    grep -q 'Makoto runtime check failed' "$work/log"
}
for tool in "$seed" "$checked"; do
    build "$tool" "$work/main.mkt"
    "$work/test"
    trap_case 's/let first = cells\[0\]/let first = cells[2]/'
    trap_case 's/a\[1\] = y/a[2] = y/'
    trap_case 's/0\.\.2/0..3/'
    trap_case 's/0\.\.2/1..0/'
    trap_case 's/if !vec_try_reserve(\&mut a, 1)/if false/'
done
reject 's/^#.*struct Cell /struct Cell /'
reject 's/let mut cells/let cells/'
reject 's/Vec<Cell> = vec_new();/Vec<Other> = vec_new();/'
reject 's/extra: Vec<Cell>/extra: Vec<Other>/'
reject 's/Cell { n: 1/Other { n: 1/'
reject 's/vec_push(\&mut a, x)/vec_push(\&mut a, 1)/'
reject 's/vec_push(\&mut a, x)/vec_push(\&a, x)/'
reject 's/touch(\&mut cells, \&extra)/touch(\&mut cells, \&cells)/'
reject 's/touch(\&mut cells, \&extra)/touch(\&mut cells[0..1], \&cells[0..2])/'
reject 's/flip(\&mut cells/flip(\&cells/'
reject 's/total(\&cells)/total(\&mut cells)/'
reject 's/a\[1\] = y/a[1] += y/'
reject 's/a\[1\] = y/a[1] = 0/'
reject 's/a\[1\] = y/a[1] = Other { n: 1, flag: true }/'
reject 's/a\[1\] = y/a = a/'
reject 's/let x = a\[i\]/a[i] = a[i]; let x = a[i]/'
reject 's/let first =/let copy = cells; let first =/'
reject 's/let first =/let copy: Vec<Cell> = cells; let first =/'
reject 's/let first =/let copy: \&[Cell] = \&cells; let first =/'
reject 's/let first =/let copy: \&mut [Cell] = \&mut cells; let first =/'
reject 's/let first =/let copy: \&mut Vec<Cell> = \&mut cells; let first =/'
reject 's/fn main() uses alloc/fn main()/'
reject 's/bool uses alloc/bool/'
reject 's/fn main()/fn bad(a: Vec<Cell>) {} fn main()/'
reject 's/fn main()/fn bad(a: \&mut [Cell]) -> \&[Cell] { \&a } fn main()/'
reject 's/^struct Table/#[derive(Copy)] struct Table/'
reject 's/let last =/let moved = cells[0]; let last =/'
printf 'Copy record vectors, slices, mutation, five runtime traps and 27 refusals passed.\n'
