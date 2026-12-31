#!/bin/sh
# Each later import must resolve to the original public declaration.
set -eu
regular=$1
checked=$2
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-later-import.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$tmp/input" <<'MKT'
mod source;
mod consumer;
fn main() {
    let n = consumer::test(4);
    assert n == 8;
}

#file source
pub fn make(x: u8) -> Cell { Cell { value: x } }
pub fn read(c: &Cell) -> u8 { c.value }
fn hidden() -> u8 { 0 }

#file consumer
pub fn noop() {}
pub fn test(x: u8) -> u8 {
    let c: Cell = make(x);
    let n: u8 = read(&c);
    n + OFFSET
}

#spec source
#[derive(Copy)]
pub struct Cell { pub value: u8 }
pub const OFFSET: u8 = 4;
pub spec fn below(x: u8) -> bool { x < 200 }
pub fn make(x: u8) -> Cell
    ensures result.value == x;
pub fn read(c: &Cell) -> u8
    ensures result == c.value;

#spec consumer
pub fn noop();
use source::Cell;
use source::make;
pub const LIMIT: u8 = 201;
use source::read;
use source::OFFSET;
use source::below;
pub fn test(x: u8) -> u8
    requires below(x)
    ensures result == x + OFFSET;

MKT
mutate() {
    sed "$1" "$tmp/input" > "$tmp/edited"
    if cmp -s "$tmp/input" "$tmp/edited"; then echo "Empty mutation $1" >&2; exit 1; fi
}
build() {
    "$1" < "$2" > "$tmp/out.c"
    "${CC:-cc}" -std=c11 -Werror=return-type "$tmp/out.c" -o "$tmp/program"
}
for exe in "$regular" "$checked"; do
    build "$exe" "$tmp/input"
    "$tmp/program"
    while IFS= read -r edit; do
        mutate "$edit"
        build "$exe" "$tmp/edited"
        "$tmp/program"
    done <<'SUCCESS'
s/pub fn noop();/pub fn noop(); pub struct Example { value: u8 }/
s/pub fn noop();/pub fn noop(); pub spec fn local(x: u8) -> bool { x < LIMIT }/
s/use source::Cell;/use source::Cell; pub struct Holder { inner: Cell }/
s/use source::Cell;/use source::Cell; pub enum Status { Present, Missing }/
/use source::Cell;/d;s/fn noop() {}/fn noop() {} use source::Cell;/
/use source::OFFSET;/d;s/fn noop() {}/fn noop() {} use source::OFFSET;/
/use source::read;/d;s/fn noop() {}/fn noop() {} use source::read;/
s/pub fn noop();/pub fn noop(); use source::below;/;/^use source::below;$/d
SUCCESS
    while IFS= read -r edit; do
        mutate "$edit"
        rc=0
        "$exe" < "$tmp/edited" > "$tmp/out.c" 2> "$tmp/err" || rc=$?
        if [ "$rc" -ne 1 ] || [ ! -s "$tmp/err" ]; then echo "Expected refusal for $edit" >&2;exit 1;fi
    done <<'REFUSE'
s/use source::Cell;/use source::Cell; use source::Cell;/
s/use source::below;/use source::below; use source::Cell;/
s/use source::read;/use source::read; use source::make;/
s/use source::below;/use source::below; use source::OFFSET;/
s/use source::read;/use source::read; use source::hidden;/
s/use source::read;/use source::read; use source::nowhere;/
s/use source::read;/use source::read; use nowhere::unused;/
s/use source::read;/use source::read; use consumer::noop;/
s/use source::read;/use source::read; pub use source::make;/
s/use source::read;/use source::read; use source::none::item;/
s/use source::read;/use source:read;/
s/use source::read;/use source::read/
s/use source::read;/use source:::read;/
s/use source::read;/use source::read as other;/
s/use source::read;/use source::*;/
s/use source::read;/use source::read; use source::main;/
s/#file consumer/#file consumer use source::Cell;/
s/#file consumer/#file consumer use source::OFFSET;/
s/fn noop() {}/fn noop() {} use source::read;/
s/pub fn noop();/pub fn noop(); pub const OFFSET: u8 = 5;/
s/pub fn noop();/pub fn noop(); struct Cell { x: u8 }/
s/pub fn noop();/pub fn noop(); spec fn below(x: u8) -> bool { true }/
s/pub fn noop();/pub fn noop(); type Cell = [u8; 4];/
s/pub fn noop() {}/pub fn noop() {} fn read(x: u8) -> u8 { x }/
s/pub struct Cell/struct Cell/
s/pub const OFFSET:/const OFFSET:/
s/pub spec fn below/spec fn below/
s/pub fn make/fn make/
s/pub fn read/fn read/
s/use source::Cell;//
s/use source::OFFSET;//
s/use source::make;//
s/use source::read;//
s/use source::below;//
REFUSE
done
# A constant and a predicate imported late both affect execution.
for edit in 's/result == x + OFFSET/result != x + OFFSET/' 's/requires below(x)/requires !below(x)/'; do
    mutate "$edit"
    build "$checked" "$tmp/edited"
    rc=0
    "$tmp/program" > "$tmp/output" 2>&1 || rc=$?
    if [ "$rc" -ne 101 ]; then echo "Expected checked trap for $edit" >&2;exit 1;fi
done
echo 'Interleaved imports passed nine clients, 34 refusals and two checked traps.'
