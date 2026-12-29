#!/bin/sh
set -eu
seed=$1
checked=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-field-options.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Field option check failed (%s)\n' "$1" >&2; exit 1; }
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
struct Header { root: [u8;2], height: u64 }
fn extract(item: &Header) -> bool {
    let expected = if item.root == [0u8; 2] { None } else { Some(item.root) };
    expected != None
}
fn bump(item: &mut Header) -> [u8; 2] {
    item.root[0] += 1;
    [7u8; 2]
}
fn main() {
    let mut a = Header { root:[7u8;2], height:42 };
    let b = Header { root:[0u8;2], height:0 };
    assert extract(&a);
    assert !extract(&b);
    assert a.root == bump(&mut a);
    assert a.root[0] == 8;
    assert a.root != bump(&mut a);
    assert a.root[0] == 9;
}
MKT
for tool in "$seed" "$checked"; do
    build "$tool" "$work/main.mkt"
    "$work/test"
done
reject 's/Some(item.root)/Some(item.absent)/'
reject 's/Some(item.root)/Some(item.root.nope)/'
reject 's/bump(\&mut a)/bump(\&a)/g'
reject 's/-> \[u8; 2\]/-> [u8; 3]/;s/^    \[7u8; 2\]/    [7u8; 3]/'
reject 's/-> \[u8; 2\]/-> [u32; 2]/;s/^    \[7u8; 2\]/    [7u32; 2]/'
reject 's/a.root == bump/a.root < bump/'
reject 's/let mut a/let a/'
cat > "$work/main.mkt" <<'MKT'
#[derive(Copy)] struct Header { root: [u8; 2], height: u64 }
fn check_root(item: &Header) -> Option<[u8;2]> {
    let expected = if item.root == [0u8; 2] { None } else { Some(item.root) };
    expected
}
fn check_height(item: &Header) -> Option<u64> {
    let expected = if item.height != 0 { Some(item.height) } else { None };
    expected
}
fn main() {
    let a = Header { root:[7u8;2], height:42 };
    let b = Header { root:[0u8;2], height:0 };
    assert check_root(&a) == Some([7u8;2]);
    assert check_root(&b) == None;
    assert check_height(&a) == Some(42u64);
    assert check_height(&b) == None;
}
MKT
for tool in "$seed" "$checked"; do
    build "$tool" "$work/main.mkt"
    "$work/test"
done
reject 's/Some(item.root)/Some(item.height)/'
reject 's/Some(item.height)/Some(item.root)/'
reject 's/Option<\[u8;2\]>/Option<[u8;3]>/'
reject 's/Option<u64>/Option<u32>/'
printf 'Inferred field options and fixed array call comparisons passed.\n'
