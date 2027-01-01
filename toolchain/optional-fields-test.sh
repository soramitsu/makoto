#!/bin/sh
set -eu
seed=$1
checked=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-optional-fields.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Optional field check failed (%s)\n' "$1" >&2; exit 1; }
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
#[derive(Copy)] struct Envelope { field: Option<Row>, extra: Option<usize>, flag: Option<Flag> }
#[derive(Copy)] struct Row { part: Option<Item> }
#[derive(Copy)] struct Item { n: usize }
#[derive(Copy)] struct Other { n: usize }
#[derive(Copy)] enum Flag { Left, Right }
fn value(x: Envelope) -> usize {
    let r = match x.field {
        Some(node) => node,
        None => { return 30; },
    };
    match r.part { Some(item) => item.n, None => 20 }
}
fn main() {
    let row = Row { part: Some(Item { n: 9 }) };
    let first = Envelope { field: Some(row), extra: Some(0), flag: Some(Flag::Left) };
    let second = Envelope { field: Some(row), extra: Some(0), flag: Some(Flag::Left) };
    let empty = Envelope { field: None, extra: None, flag: None };
    let mut other = first;
    assert value(first) == 9;
    assert value(empty) == 30;
    assert empty == empty && first == second && first != empty;
    other.extra = None;
    assert first != other;
    other.extra = Some(0);
    other.flag = Some(Flag::Right);
    assert first != other;
    other.flag = Some(Flag::Left);
    assert first == other;
    other.field = Some(Row { part: None });
    assert value(other) == 20;
    assert first != other;
    other.field = Some(Row { part: Some(Item { n: 4 }) });
    assert value(other) == 4;
    assert first != other;
}
MKT
for tool in "$seed" "$checked"; do
    build "$tool" "$work/main.mkt"
    "$work/test"
done
reject 's/Some(row)/row/'
reject 's/Some(row)/Some(Item { n: 4 })/'
reject 's/Some(Item { n: 9 })/Some(Other { n: 9 })/'
reject 's/Some(0)/Some(false)/'
reject 's/extra: Some(0)/extra: Some(0u8)/'
reject 's/Some(Flag::Right)/Some(0)/'
reject 's/part: Option<Item>/part: Option<Row>/'
reject 's/part: Option<Item>/part: Option<Envelope>/'
reject 's/part: Option<Item>/part: Option<\&Item>/'
reject 's/^#.*struct Item /struct Item /'
reject 's/^#.*struct Row /struct Row /'
reject 's/other.extra = None/other.extra = first.field/'
reject 's/other.extra = None/first.extra = None/'
reject 's/other.extra = None/other.missing = None/'
reject 's/struct Item { n: usize }/struct Item { n: usize, span: [u8; 65535] }/'
reject 's/Option<usize>/Option<[u8; 4]>/'
printf 'Optional Copy fields, nested equality, mutation and 16 refusals passed.\n'
cat > "$work/main.mkt" <<'MKT'
mod wire;
mod local;
fn main() { assert local::verify(); }
#file wire
pub fn read(n: u8) -> Result<Entry, Error> {
    if n == 0 { return Err(Error::Empty); }
    Ok(Entry { n: n })
}
pub fn code() -> Option<Error> { Some(Error::Empty) }
#file local
use wire::Entry;
pub fn verify() -> bool {
    let a: Result<Entry, wire::Error> = wire::read(4);
    let x: u8 = match a { Ok(row) => row.n, Err(_) => 0 };
    let b: Result<wire::Entry, wire::Error> = wire::read(0);
    let y: u8 = match b { Ok(_) => 0, Err(_) => 3 };
    let z: Option<wire::Error> = wire::code();
    x == 4 && y == 3 && z != None
}
#spec wire
#[derive(Copy)] pub enum Error { Empty, Error }
#[derive(Copy)] pub struct Entry { pub n: u8 }
pub fn read(n: u8) -> Result<Entry, Error>;
pub fn code() -> Option<Error>;
#spec local
#[derive(Copy)] enum Error { Empty }
pub fn verify() -> bool;
MKT
for tool in "$seed" "$checked"; do
    build "$tool" "$work/main.mkt"
    "$work/test"
done
reject 's/Result<Entry, wire::Error>/Result<Entry, Error>/'
reject 's/Result<wire::Entry, wire::Error>/Result<wire::Entry, Error>/'
reject 's/Option<wire::Error>/Option<Error>/'
reject 's/Option<wire::Error>/Option<wire::Unknown>/'
reject 's/Option<wire::Error>/Option<missing::Error>/'
reject 's/wire::code();/Some(wire::Error);/'
reject 's/pub enum Error/enum Error/'
reject 's/pub n: u8/n: u8/'
printf 'Qualified enum arguments and eight nominal or visibility refusals passed.\n'
