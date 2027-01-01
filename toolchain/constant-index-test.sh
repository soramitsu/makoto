#!/bin/sh
set -eu
seed=$1
checked=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-constant-index.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Constant index check failed (%s)\n' "$1" >&2; exit 1; }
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
mod service;
mod payload;
mod other;
const VALUE: u32 = 11;
use service::select;
fn main() {
    assert select(0) == 42;
    assert select(1) == 5;
    assert VALUE == 11;
}
#file service
const VALUE: u32 = 5;
use payload::Record;
const ZERO: u32 = 0;
use payload::ALT;
pub fn select(n: u32) -> u32 {
    let v = Record { first:VALUE, second:ALT, valid:false };
    if (if n != ZERO { v.first } else { v.second }) == 42 { return ALT; }
    return VALUE;
}
#file payload
#[derive(Copy)]
pub struct Record { pub first: u32, pub second: u32, pub valid: bool }
#file other
const ALT: u32 = 3;
#spec service
use other::LIMIT;
pub fn select(n: u32) -> u32
    ensures result == ALT || result == LIMIT;
#spec payload
pub const ALT: u32 = 42;
#spec other
pub const LIMIT: u32 = 5;
MKT
for tool in "$seed" "$checked"; do
    build "$tool" "$work/main.mkt"
    "$work/test"
done
reject 's/use payload::ALT;/use payload::ALT; use other::ALT;/'
reject 's/use payload::ALT;/use other::ALT;/'
reject 's/pub const ALT/const ALT/'
reject 's/pub const LIMIT/const LIMIT/'
reject 's/const ZERO:/const ALT:/;s/n != ZERO/n != ALT/'
reject 's/use other::LIMIT;/use other::LIMIT; const VALUE: u32 = 6;/'
reject 's/!= ZERO/!= MISSING/'
reject 's/v.second/v.valid/'
reject 's/v.first/v.unknown/'
reject 's/v.first/v.first.bad/'
reject 's/pub second/second/'
reject 's/use payload::Record;/use payload::Record; use payload::Record;/'
printf 'Indexed constant resolution, conditional field types and 12 refusals passed.\n'
