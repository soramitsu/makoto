#!/bin/sh
# One concrete implementation supplies the distinct nominal type used
# by all annotations, methods, implementations and model companions.
set -eu
seed=$1
checked=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-generic-record.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Generic record failed (%s)\n' "$1" >&2; exit 1; }
build() {
    "$1" < "$2" > "$work/run.c" || fail "$2"
    cc -std=c11 -Werror=return-type "$work/run.c" -o "$work/run"
}
reject() {
    sed "$1" "$work/input" > "$work/bad"
    if cmp -s "$work/bad" "$work/input"; then fail "absent mutation $1"; fi
    for tool in "$seed" "$checked"; do
        rc=0
        "$tool" < "$work/bad" > "$work/bad.c" 2> "$work/err" || rc=$?
        [ "$rc" = 1 ] || fail "$1"
    done
}
run() {
    for tool in "$seed" "$checked"; do
        build "$tool" "$work/input"
        "$work/run"
    done
}
cat > "$work/input" <<'MKT'
#[derive(Copy)]
struct Pair<K, V> { left: K, right: V, }
impl Pair<u32, bool> {
    fn make(x: u32, ok: bool) -> Pair<u32, bool> {
        Pair { left: x, right: ok }
    }
    fn amend(&mut self, x: u32) { self.left = x; }
    fn read(&self) -> u32 {
        if self.right { return self.left; }
        0
    }
}
fn number(p: Pair<u32, bool>) -> u32 { p.left }
fn main() {
    let mut pair: Pair<u32, bool> = Pair::make(12, true);
    assert number(pair) == 12;
    pair.amend(31);
    assert pair.read() == 31;
}
MKT
run
reject 's/Pair<K, V>/Pair<K, K>/'
reject 's/Pair<K, V>/Pair<K>/'
reject 's/Pair<K, V>/Pair<u8, V>/'
reject 's/Pair<K, V>/Pair<k, V>/'
reject 's/Pair<K, V>/Pair<K,V,S>/'
reject 's/left: K/left: u32/'
reject 's/impl Pair<u32, bool>/impl Pair<u32, V>/'
reject 's/impl Pair<u32, bool>/impl Pair<u64, bool>/'
reject 's/impl Pair<u32, bool>/impl Pair<u32, bool, u8>/'
reject 's/impl Pair<u32, bool>/impl Pair/'
reject 's/impl Pair<u32, bool>/impl Pair<u32 bool>/'
reject 's/Pair<u32, bool> =/Pair<bool,u32> =/'
reject 's/Pair<u32, bool> =/Pair<u32> =/'
reject 's/Pair<u32, bool> =/Pair<u32, bool>> =/'
reject 's/Pair<u32, bool> =/Pair =/'
reject 's/-> Pair<u32, bool>/-> Pair/'
reject 's/left: x/left: ok/'
reject 's/let mut pair/let pair/'
reject 's/pair.amend(31)/pair.amend(false)/'
reject 's/struct Pair/struct Pair { x: usize } struct Pair/'
cat > "$work/input" <<'MKT'
mod values;
fn main() { assert values::take() == 55; }
#file values
impl Box<u64> {
    pub fn make(x: u64) -> Box<u64> {
        Box { item: x }
    }
}
pub fn take() -> u64 {
    let value: Box<u64> = Box::make(55);
    value.item
}
#spec values
#[derive(Copy)]
pub struct Box<T> {
    pub item: T,
}
impl Box<u64> {
    pub fn make(x: u64) -> Box<u64>
        ensures result.item == x;
}
pub fn take() -> u64 ensures result == 55;
example take() == 55;
MKT
run
reject 's/value: Box<u64>/value: Box<u32>/'
reject 's/value.item/value.bad/'
reject 's/pub item: T/pub item: Unknown/'
reject 's/impl Box<u64>/impl Box<T>/'
reject 's/Box<u64>/Box<Unknown>/g'
sed 's/result.item == x/result.item != x/' "$work/input" > "$work/bad"
build "$checked" "$work/bad"
rc=0
"$work/run" 2> "$work/err" || rc=$?
[ "$rc" = 101 ] || fail postcondition
cat > "$work/input" <<'MKT'
struct Buffer<T> { data: T }
impl Buffer<Vec<u8>> {
    fn fresh() -> Buffer<Vec<u8>> uses alloc {
        let bytes: Vec<u8> = vec_new();
        Buffer { data: bytes }
    }
}
fn main() uses alloc {
    let buf: Buffer<Vec<u8>> = Buffer::fresh();
    assert buf.data.len() == 0;
}
MKT
run
reject 's/buf: Buffer<Vec<u8>>/buf: Buffer<Vec<u16>>/'
reject 's/buf: Buffer<Vec<u8>>/buf: Buffer<Vec<u8> > >/'
reject 's/Buffer<Vec<u8>>/Buffer<Vec<T>>/g'
reject 's/Buffer<Vec<u8>>/Buffer<Vec<u32>>/g'
reject 's/Buffer<Vec<u8>>/Buffer<\&[u8]>/g'
reject 's/assert buf.data.len()/let copy: Buffer<Vec<u8>> = buf; assert buf.data.len()/'
echo 'Generic records passed scalar, Boolean, owned vector and companion cases, 31 refusals and a runtime contract failure.'
