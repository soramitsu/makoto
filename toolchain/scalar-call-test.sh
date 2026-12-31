#!/bin/sh
set -eu
seed=$1
checked=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-scalar-call.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Scalar statement check failed (%s)\n' "$1" >&2; exit 1; }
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
mod table;
fn main() {
    let mut data: [u8; 1] = [2];
    set(&mut data);
    table::update(&mut data, 2);
    assert data[0] == 5;
}
fn set(data: &mut [u8]) -> u8 { data[0] += 1; data[0] }
struct Mark { ready: bool }
fn mark() -> Mark { Mark { ready: true } }
fn ink() -> u8 uses io { 5 }
#file table
pub fn update(data: &mut [u8], delta: u8) -> bool {
    data[0] += delta;
    false
}
#spec table
pub fn update(data: &mut [u8], delta: u8) -> bool
    requires data.len() > 0 && delta < 10
    ensures !result;
MKT
for tool in "$seed" "$checked"; do
    build "$tool" "$work/main.mkt"
    "$work/test"
    mutate 's/update(\&mut data, 2)/update(\&mut data, 11)/'
    build "$tool" "$work/bad.mkt"
    code=0
    "$work/test" </dev/null > "$work/log" 2>&1 || code=$?
    [ "$code" = 101 ] || fail "Precondition status $code"
    grep -q 'Makoto runtime check failed' "$work/log"
done
reject 's/set(\&mut data);/mark();/'
reject 's/set(\&mut data);/ink();/'
reject 's/set(\&mut data);/set(\&mut data) + 1;/'
reject 's/set(\&mut data);/set(\&data);/'
reject 's/update(\&mut data, 2);/update(\&mut data, true);/'
reject 's/update(\&mut data, 2);/update(\&mut data);/'
reject 's/table::update/update/'
reject 's/table::update/table::unknown/'
reject 's/table::update(\&mut data, 2);/table::update(\&mut data, data[0]);/'
printf 'Standalone scalar calls, effects, side effects and nine refusals passed.\n'
