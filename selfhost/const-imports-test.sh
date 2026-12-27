#!/bin/sh
set -eu
seed=$1
checked=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-const-imports.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Constant and import check failed (%s)\n' "$1" >&2; exit 1; }
build() {
    "$1" < "$2" > "$work/test.c" || fail "$2"
    cc -std=c11 -Werror=return-type -O1 "$work/test.c" -o "$work/test"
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
mod values;
mod types;
const LABEL: [u8;3] = b"abc";
use values::row;
const INIT: usize = 6;
use types::Span;
fn main() {
    let v = Span { at:1, end:3 };
    let mut copy = match row(v) {
        Some(v) => v,
        None => { assert false; return; }
    };
    copy.value = match values::select(copy.value) {
        Some(v) => v,
        None => { assert false; return; }
    };
    assert v.at == 1 && copy.value.at == 2 && copy.value.end == 3;
    assert LABEL[1] == 98 && INIT == 6;
}
#file values
const EXPECTED: usize = 3;
use types::Span;
const LOWER: usize = 1;
use types::Row;
pub fn row(s: Span) -> Option<Row> {
    if s.end != EXPECTED { return None; }
    Some(Row { value:s })
}
pub fn select(s: Span) -> Option<Span> {
    if s.at != LOWER { return None; }
    Some(Span { at:s.at + 1, end:s.end })
}
#file types
#[derive(Copy)]
pub struct Span { pub at: usize, pub end: usize }
#[derive(Copy)]
pub struct Row { pub value: Span }
MKT
for tool in "$seed" "$checked"; do
    build "$tool" "$work/main.mkt"
    "$work/test"
done
reject 's/use types::Row;/use types::Row; use types::Span;/'
reject 's/const LOWER:/const Span:/;s/!= LOWER/!= Span/'
reject 's/use types::Row;/use types::Row; use values::select;/'
reject 's/use values::row;/use values::missing;/'
reject 's/use types::Span;/use wrong::Span;/'
reject 's/pub fn row/fn row/'
reject 's/pub struct Row/struct Row/'
reject 's/pub value: Span/value: Span/'
reject 's/let mut copy/let copy/'
reject 's/copy.value = match/copy.missing = match/'
reject 's/Some(v) => v,/Some(v) => v.at,/'
mutate 's/const INIT: usize = 6;/fn limit() {} const INIT: usize = 6;/'
for tool in "$seed" "$checked"; do
    build "$tool" "$work/bad.mkt"
    "$work/test"
done
reject 's/const INIT: usize = 6;/fn limit() {} const INIT: usize = 6; const INIT: usize = 7;/'
printf 'Interleaved constants and imports, Copy arm scope and field matches passed.\n'
