#!/bin/sh
set -eu
seed=$1
checked=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-match-fields.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Match field check failed (%s)\n' "$1" >&2; exit 1; }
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
#[derive(Copy)] struct Index { pos: usize }
#[derive(Copy)] struct Data { item: Index, path: [u8; 2] }
fn copy(dst: &mut [u8], src: &[u8]) -> Option<usize> {
    dst[1] = src[0];
    Some(17)
}
fn change(c: &mut Data, value: Option<usize>) {
    c.item.pos = match value {
        Some(v) => v,
        None => { 33 }
    };
}
fn main() {
    let mut c: Data = Data { item: Index { pos: 0 }, path: [6u8, 9] };
    let mut path = [0u8; 2];
    c.item.pos = match copy(&mut path, &c.path) { Some(v) => v, None => { return; } };
    assert c.item.pos == 17 && path[1] == 6;
    change(&mut c, Some(31));
    assert c.item.pos == 31;
    change(&mut c, None);
    assert c.item.pos == 33;
}
MKT
for tool in "$seed" "$checked"; do
    build "$tool" "$work/main.mkt"
    "$work/test"
done
reject 's/c.item.pos = match value/c.item.unknown = match value/'
reject 's/c.item.pos = match value/c.unknown.pos = match value/'
reject 's/c.item.pos = match value/c.path = match value/'
reject 's/c.item.pos = match value/c.item = match value/'
reject 's/c.item.pos = match value/c.path.pos = match value/'
reject 's/fn change(c: \&mut Data/fn change(c: \&Data/; s/change(\&mut c,/change(\&c,/g'
reject 's/Some(v) => v,/Some(v) => true,/'
reject 's/None => { 33 }/None => { false }/'
reject 's/None => { 33 }/None => { }/'
reject 's/copy(\&mut path, \&c.path)/copy(\&mut path, \&path)/'
reject 's/copy(\&mut path, \&c.path)/copy(\&mut c.path, \&c.path)/'
reject 's/copy(\&mut path, \&c.path)/copy(\&mut path, \&c.path[path[0] as usize..2])/'
echo 'Nested match destinations, field labels and 12 refusals passed.'
