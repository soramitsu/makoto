#!/bin/sh
set -eu
seed=$1
checked=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-record-return.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Record return check failed (%s)\n' "$1" >&2; exit 1; }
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
#[derive(Copy)]
struct Limit { id: [u8;2], marker: bool }
struct State { index: usize }
const EMPTY: State = State { index: 0 };
fn clear() -> State { EMPTY }
fn read(start: usize) -> State {
    let mut s = State { index: start };
    s.index += 1;
    if start == 0 { return s; }
    s.index += 1;
    s
}
fn id(x: Option<Limit>) -> [u8; 2] {
    let got = match x {
        Some(entry) => entry.id,
        None => [0u8;2],
    };
    got
}
fn main() {
    let a = Limit { id: [1,2], marker:true };
    let b = Limit { id: [3,4], marker:false };
    assert a == Limit { id:[1,2],marker:true } && b != Limit { id:[3,4],marker:true };
    assert id(Some(a)) == [1,2] && id(None) == [0,0];
    let empty = clear();
    assert empty.index == 0;
    let first = read(0);
    let second = read(4);
    assert first.index == 1 && second.index == 6;
}
MKT
for tool in "$seed" "$checked"; do
    build "$tool" "$work/main.mkt"
    "$work/test"
done
reject 's/Some(entry) => entry.id/Some(entry) => entry.marker/'
reject 's/Some(entry) => entry.id/Some(entry) => entry.absent/'
reject 's/Some(entry) => entry.id/Some(entry) => entry.id[0]/'
reject 's/None => \[0u8;2\]/None => [0u8;3]/'
reject 's/None => \[0u8;2\]/None => [0u32;2]/'
reject 's/None => \[0u8;2\]/Some(other) => other.id/'
reject 's/return s;/return \&s;/'
reject 's/s.index += 1;/let duplicate = s; s.index += 1;/'
reject 's/return s;/return s.index;/'
reject 's/    s$/    first/'
reject 's/fn main() {/fn bad(s: \&State) -> State { s } fn main() {/'
reject 's/fn main() {/struct Other { index: usize } fn bad() -> State { let s = Other { index: 2 }; s } fn main() {/'
reject 's/b != Limit/b < Limit/'
reject 's/b != Limit { id:/b != Limit { missing:/'
reject 's/id:\[1,2\],marker:true/id:[1,2],id:[1,2],marker:true/'
reject 's/marker:true };/marker:true }/'
printf 'Local owner returns, record comparisons and fixed array match arms passed.\n'
