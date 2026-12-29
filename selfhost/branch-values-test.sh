#!/bin/sh
set -eu
seed=$1
checked=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-branch-values.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Branch value check failed (%s)\n' "$1" >&2; exit 1; }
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
fn count(scanned: Option<usize>) -> usize {
    let mut v: u32 = 42;
    let mut n: usize = 1;
    n = match scanned {
        Some(v) => v,
        None => { return 0; }
    };
    assert v == 42u32;
    v += 1;
    assert v == 43u32;
    return n;
}
fn main() {
    assert count(Some(9)) == 9;
    assert count(None) == 0;
    assert radix(120) == Some(16u64);
    assert radix(111) == Some(8u64);
    assert radix(98) == Some(2u64);
    assert radix(99) == None;
}
fn radix(b: u8) -> Option<u64> {
    let mut r: u64 = 0;
    r = if b == 120 { 16 } else if b == 111 { 8 } else if b == 98 { 2 } else { return None; };
    Some(r)
}
MKT
for tool in "$seed" "$checked"; do
    build "$tool" "$work/main.mkt"
    "$work/test"
done
reject 's/Some(v) => v,/Some(v) => { v += 1; v },/'
reject 's/Some(v) => v,/Some(n) => n,/'
reject 's/Some(v) => v,/Some(scanned) => scanned,/'
reject 's/Some(v) => v,/Some(v) => v + 2u32,/'
reject 's/Some(v) => v,/Some(v) => true,/'
reject 's/let mut v: u32 = 42;/let mut v = [42u32; 2];/; s/assert v == 42u32;/assert v[0] == 42u32;/; /v += 1;/d; /assert v == 43u32;/d'
reject 's/let mut r: u64/let r: u64/'
reject 's/else { return None; };/else { return true; };/'
reject 's/else { return None; };/else { };/'
reject 's/else { return None; };/else { 2u8 };/'
reject 's/else { return None; };/else { 2; };/'
reject 's/else { return None; };/else { let mut t: u64 = 42; };/'
echo 'Scoped scalar captures, conditional returns and 12 refusals passed.'
