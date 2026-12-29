#!/bin/sh
set -eu
seed=$1
checked=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-nested-statement.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Nested statement check failed (%s)\n' "$1" >&2; exit 1; }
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
fn next(x: u8) -> Option<u8> {
    if x == 0 { return None; }
    Some(x + 1)
}
fn decode(x: Option<u8>) -> Option<u8> {
    match x {
        Some(a) => match next(a) {
            Some(b) => { return Some(b); }
            None => { return None; }
        },
        None => {}
    }
    Some(8)
}
fn note(k: &mut u8) {
    k += 1;
}
fn probe(x: Option<u8>) -> u8 {
    let mut count = 0u8;
    match x {
        Some(a) => match next(a) {
            Some(b) => { note(&mut count); }
            None => {}
        },
        None => {}
    }
    count + 3
}
fn tail(x: Option<u8>) -> u8 {
    match x {
        Some(a) => match next(a) {
            Some(b) => b,
            None => 4,
        },
        None => 9,
    }
}
fn main() {
    assert decode(Some(2)) == Some(3);
    assert decode(Some(0)) == None;
    assert decode(None) == Some(8);
    assert probe(Some(2)) == 4 && probe(Some(0)) == 3 && probe(None) == 3;
    assert tail(Some(2)) == 3 && tail(Some(0)) == 4 && tail(None) == 9;
}
MKT
for tool in "$seed" "$checked"; do
    build "$tool" "$work/main.mkt"
    "$work/test"
done
reject 's/{ return Some(b); }/{ Some(b) }/'
reject 's/{ return Some(b); }/Some(b),/'
reject 's/{ return Some(b); }/{ return Some(true); }/'
reject 's/{ return Some(b); }/{ if true { Some(b) } else { None } }/'
reject 's/{ note(\&mut count); }/{ b }/'
reject 's/{ note(\&mut count); }/{ note(\&count); }/'
reject 's/    count + 3/    count + b/'
reject 's/    count + 3/    count + a/'
reject 's/Some(b) => b,/Some(b) => {},/'
reject 's/None => 4,/Some(c) => c,/'
reject 's/Some(a) => match next(a)/Some(a) => match next(true)/'
reject 's/None => { return None; }//'
printf 'Nested statement matches, arm-local captures and return checks passed.\n'
