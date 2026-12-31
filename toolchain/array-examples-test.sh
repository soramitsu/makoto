#!/bin/sh
set -eu
seed=$1
checked=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-array-examples.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Array example check failed (%s)\n' "$1" >&2; exit 1; }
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
trap_bad() {
    mutate "$1"
    build "$checked" "$work/bad.mkt"
    rc=0
    "$work/test" > "$work/out" 2> "$work/err" || rc=$?
    [ "$rc" -eq 101 ] || fail "$1"
}
cat > "$work/main.mkt" <<'MKT'
mod samples;
fn main(){}
#file samples
#[derive(Copy)] struct Count { n: u64 }
fn test(c: Option<Count>) -> u64 {
    let v = match c {
        Some(w) => w.n,
        None => { return 0; }
    };
    v
}
#[test]
fn number() { assert test(Some(Count{n:42})) == 42; }
pub fn value(bytes: &[u8], flag: Mode) -> Option<[u8; 2]> {
    if bytes.len() == 2 && flag == Mode::Yes { Some([1u8, 2]) } else { None }
}
pub fn equal(a: &[u8;2], b: &[u8;2]) -> bool { a[0] == b[0] }
pub fn first(flags: &[bool]) -> bool { flags.len() > 0 && flags[0] }
#spec samples
#[derive(Copy)] pub enum Mode { Yes, No }
pub fn value(bytes: &[u8], flag: Mode) -> Option<[u8; 2]>
    ensures match result {
        Some(k) => bytes.len() == 2 && flag == Mode::Yes && k[0] == 1 && k[1] == 2,
        None => bytes.len() != 2 || flag == Mode::No,
    };
example value([9,9],Mode::Yes) == Some([1u8,2]);
example value([9,9],Mode::Yes) != Some([1u8;2]);
example value([9,9],Mode::No) == None;
example value([9,9],Mode::Yes) != None;
pub fn equal(a: &[u8;2], b: &[u8;2]) -> bool
    ensures result == (a[0] == b[0]);
example equal([1,2], [1,3]) == true;
example equal([1,2], [2,1]) != true;
pub fn first(flags: &[bool]) -> bool
    ensures result == (flags.len() > 0 && flags[0]);
example first([true,false]) == true;
example first([false;2]) != true;
MKT
build "$seed" "$work/main.mkt"
"$work/test"
build "$checked" "$work/main.mkt"
[ "$(grep -c '^m_bool admitted=1;' "$work/test.c")" -eq 8 ] || fail 'example count'
"$work/test"
trap_bad 's/== Some(\[1u8,2\])/== Some([1u8,3])/'
trap_bad 's/!= Some(\[1u8;2\])/!= Some([1u8,2])/'
trap_bad 's/Mode::No) == None/Mode::No) != None/'
trap_bad 's/flags\[0\]);/!flags[0]);/'
trap_bad 's/== (a\[0\] == b/== (a[0] != b/'
reject 's/== Some(\[1u8,2\])/== Some([1u8,2,3])/'
reject 's/== Some(\[1u8,2\])/== Some([1u8,2u32])/'
reject 's/!= Some(\[1u8;2\])/!= Some([1u8;65536])/'
reject 's/!= Some(\[1u8;2\])/!= Some([1u8;0])/'
reject 's/!= Some(\[1u8;2\])/!= Some([256;2])/'
reject 's/!= Some(\[1u8;2\])/!= Some(bytes)/'
reject 's/!= Some(\[1u8;2\])/!= Some([1u8;2],true)/'
reject 's/equal(\[1,2\],/equal([1],/'
reject 's/first(\[true,false\])/first([true,1u8])/'
reject 's/first(\[false;2\])/first([1;2])/'
reject 's/Some(w) => w.n/Some(w) => w.z/'
reject 's/Some(w) => w.n/Some(w) => q.n/'
reject 's/None => { return 0; }/None => true/'
echo 'Eight closed examples, five runtime traps and 13 array and projection refusals passed.'
