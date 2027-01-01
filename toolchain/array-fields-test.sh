#!/bin/sh
set -eu
seed=$1
checked=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-array-fields.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Array field check failed (%s)\n' "$1" >&2; exit 1; }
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
struct Info { data: [u8;3], wide: [u32;2] }
struct State { info: Info, suite: u8 }
fn put(s: &mut State, data: Option<[u8;3]>, value: Option<[u32;2]>) -> bool {
    s.info.data = match data {
        Some(good) => good,
        None => { return false; }
    };
    s.info.wide = match value {
        Some(good) => { good }
        None => [6u32,7],
    };
    s.suite = if s.info.data[0] == 3 { 1u8 } else if s.info.data[0] == 1 { 2u8 } else { return false; };
    true
}
fn length(x: Option<usize>) -> usize {
    let label = b"abc";
    assert label.len() == 3;
    let label = match x {
        Some(good) => good,
        None => label.len(),
    };
    label
}
fn main() {
    let mut state = State { info: Info { data:[1,2,3], wide:[4,5] }, suite:0 };
    let ok = put(&mut state, Some([3u8,4,5]), Some([7u32,9]));
    assert ok && state.suite == 1 && state.info.data[2] == 5 && state.info.wide[0] == 7;
    let missing = put(&mut state, None, None);
    assert !missing && state.info.wide[1] == 9;
    let reset = put(&mut state, Some([1u8,2,3]), None);
    assert reset && state.suite == 2 && state.info.wide[0] == 6 && state.info.wide[1] == 7;
    assert length(None) == 3 && length(Some(6)) == 6;
}
MKT
for tool in "$seed" "$checked"; do
    build "$tool" "$work/main.mkt"
    "$work/test"
done
reject 's/data: Option<\[u8;3\]>/data: Option<[u8;2]>/'
reject 's/None => \[6u32,7\]/None => [6u32]/'
reject 's/None => \[6u32,7\]/None => [6u8,7]/'
reject 's/Some(good) => { good }/Some(good) => { [8u32;3] }/'
reject 's/s.info.data = match/s.info.no_field = match/'
reject 's/s.info.data = match/s.info.wide = match/'
reject 's/s: \&mut State/s: \&State/'
reject 's/Some(good) => good,/Some(s) => s,/'
reject 's/s.suite = if/s.unknown = if/'
reject 's/{ 2u8 }/{ true }/'
reject 's/let label = b"abc"/let label = b"abc"; let mut label = 17usize/'
reject 's/fn length(x: Option<usize>)/fn length(x: Option<usize>, label: usize)/'
printf 'Projected array matches, conditional assignments and static byte literal scope passed.\n'
