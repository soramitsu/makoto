#!/bin/sh
set -eu
seed=$1
checked=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-record-series.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Record series check failed (%s)\n' "$1" >&2; exit 1; }
build() {
    "$1" < "$2" > "$work/test.c" || fail "$2"
    cc -std=c11 -Werror=return-type -O1 -DMAKOTO_TEST "$work/test.c" -o "$work/test"
}
mutate() {
    sed "$1" "$work/main.mkt" > "$work/bad.mkt"
    if cmp -s "$work/main.mkt" "$work/bad.mkt"; then fail "$1 absent"; fi
}
reject() {
    mutate "$1"
    rc=0
    "$checked" < "$work/bad.mkt" > "$work/bad.c" 2> "$work/err" || rc=$?
    [ "$rc" -eq 1 ] || fail "$1"
}
cat > "$work/main.mkt" <<'MKT'
mod store;
fn main() {}
#file store
pub fn read(data: &[Cell]) -> Cell { data[0] }
pub fn rewrite(data: &mut [Cell]) {
    if data.len() > 0 { data[0] = FIXED; }
}
pub fn append(data: &mut Vec<Cell>, item: Cell) -> bool {
    if !vec_try_reserve(&mut data, 1) { return false; }
    vec_push(&mut data, item);
    true
}
#spec store
#[derive(Copy)] pub struct Cell { pub code: u8 }
#[derive(Copy)] pub struct Other { pub code: u8 }
pub const FIXED: Cell = Cell { code: 5 };
pub fn read(data: &[Cell]) -> Cell
    requires 0 < data.len()
    ensures result == data[0];
pub fn rewrite(data: &mut [Cell])
    ensures data.len() == old(data).len()
    ensures data.len() > 0 ==> data[0] == FIXED;
pub fn append(data: &mut Vec<Cell>, item: Cell) -> bool uses alloc
    ensures result ==> data.len() == old(data).len() + 1;
example read([FIXED, Cell { code: 6 }]) == FIXED;
example read([FIXED]) != Cell { code: 8 };
example rewrite([Cell { code: 1 }] => [FIXED]);
example append([] => [FIXED], FIXED) == true;
example append([FIXED] => [FIXED], FIXED) != true;
MKT
build "$seed" "$work/main.mkt"
"$work/test"
build "$checked" "$work/main.mkt"
[ "$(grep -c '^m_bool admitted=' "$work/test.c")" = 5 ]
"$work/test"
for change in 's/=> \[FIXED\]);/=> [Cell { code: 9 }]);/' 's/\[\] => \[FIXED\]/[] => []/' 's/read(\[FIXED\])/read([])/'; do
    mutate "$change"
    build "$checked" "$work/bad.mkt"
    code=0
    "$work/test" </dev/null > "$work/log" 2>&1 || code=$?
    [ "$code" = 101 ] || fail "$change"
    grep -q 'Makoto runtime check failed' "$work/log"
done
reject 's/=> \[FIXED\]);/=> []);/'
reject 's/=> \[FIXED\]);/=> [FIXED, FIXED]);/'
reject 's/=> \[FIXED\]);/=> [Other { code: 5 }]);/'
reject 's/=> \[FIXED\]);/=> [data]);/'
reject 's/=> \[FIXED\]);/=> [Cell { code: true }]);/'
reject 's/read(\[FIXED\])/read([FIXED] => [FIXED])/'
reject 's/read(\[FIXED\])/read([FIXED,,FIXED])/'
reject 's/read(\[FIXED\])/read([9])/'
reject 's/\[\] => \[FIXED\]/[]/'
reject 's/\[\] => \[FIXED\]/[] => [item]/'
reject 's/\[\] => \[FIXED\]/[] => [Other { code: 9 }]/'
printf 'Typed Copy record transitions, three traps and eleven refusals passed.\n'
