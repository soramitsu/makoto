#!/bin/sh
# Exercise old fields, model results and immutable byte updates. Every
# array comparison uses its actual shape and both original values.
set -eu
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-model-array.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
ulimit -c 0
fail() { echo "Array model failed ($1)" >&2; exit 1; }
cat > "$tmp/good" <<'MKT'
mod basis;
mod sample;
fn main() {
    let mut s = sample::start();
    sample::change(&mut s);
    let mut row = [4u16, 9u16];
    sample::keep(&mut row);
    assert sample::fits(b"az");
    assert !sample::fits(b"a");
    let data = sample::bytes();
    assert data[1] == 122;
}
#file basis
pub fn number() -> u8 { 97 }
#file sample
#[derive(Copy)]
pub struct Row { pub words: [u32; 2], pub tag: [u8; 2] }
pub fn start() -> Row { Row { words: [7u32, 9u32], tag: [97u8, 122u8] } }
pub fn change(s: &mut Row) { s.words[0] = 4; }
pub fn keep(row: &mut [u16; 2]) {}
pub fn fits(input: &[u8]) -> bool { input == b"az" }
pub fn bytes() -> [u8; 2] { [97u8, 122u8] }
#spec basis
pub fn number() -> u8 ensures result == 97;
pub spec fn values() -> [u8; 2] { [97u8, 122u8] }
#spec sample
const DATA: [u8; 2] = [97, 122];
const SHORT: [u8; 1] = [97];
const WIDE: [u32; 2] = [97, 122];
spec fn replaced(a: [u32; 2]) -> [u32; 2] { a.update(0, 4u32) }
spec fn amended(s: Row) -> Row { Row { words: replaced(s.words), tag: s.tag } }
spec fn valid(x: Seq<u8>) -> bool {
    x.len() == 2 && x.update(0, 33u8)[0] == 33 && x[0] == 97 && x[1] == 122
}
pub fn start() -> Row
    ensures result.tag == basis::values()
    ensures result.words == [7u32, 9u32]
    ensures valid(result.tag);
pub fn change(s: &mut Row)
    ensures s.words == replaced(old(s).words)
    ensures s.words == amended(old(s)).words
    ensures s.tag == old(s).tag;
pub fn keep(row: &mut [u16; 2]) ensures row == old(row);
pub fn fits(input: &[u8]) -> bool ensures result <==> input == basis::values();
pub fn bytes() -> [u8; 2]
    ensures result == basis::values()
    ensures valid(basis::values())
    ensures valid([97u8, 122u8]);
example bytes() == DATA;
example bytes() != DATA.update(1, 0);
MKT
build() {
    "$tool" < "$1" > "$tmp/out.c"
    set -- -std=c11 -Werror=return-type -Werror=incompatible-pointer-types "$tmp/out.c"
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" -o "$tmp/app"
}
for tool in "$1" "$2"; do
    build "$tmp/good"
    "$tmp/app"
done
reject() {
    sed "$1" "$tmp/good" > "$tmp/edit"
    if cmp -s "$tmp/good" "$tmp/edit"; then fail "no edit $1"; fi
    code=0
    "$tool" < "$tmp/edit" > "$tmp/out.c" 2> "$tmp/error" || code=$?
    [ "$code" = 1 ] && [ -s "$tmp/error" ] || fail "$1"
    count=$((count+1))
}
[ "$(grep -c '^m_bool admitted=1;' "$tmp/out.c")" -eq 2 ] || fail proposals
"${CC:-cc}" -std=c11 -DMAKOTO_TEST "$tmp/out.c" -o "$tmp/examples"
"$tmp/examples"
count=0
reject 's/bytes() == DATA/bytes() == SHORT/'
reject 's/bytes() == DATA/bytes() == WIDE/'
reject 's/bytes() == DATA/bytes() == missing/'
reject 's/DATA.update(1/DATA.update(2/'
reject 's/result.tag == basis/result.words == basis/'
reject 's/result.words == \[7u32, 9u32\]/result.words == [7u32]/'
reject 's/result.words == \[7u32, 9u32\]/result.words == [7u8, 9u8]/'
reject 's/replaced(old(s).words)/replaced(old(s).tag)/'
reject 's/amended(old(s)).words/amended(old(s)).missing/'
reject 's/amended(old(s)).words/amended(old(s)).tag/'
reject 's/row == old(row)/row < old(row)/'
reject 's/row == old(row)/row == old(unknown)/'
reject 's/valid(\[97u8/valid([97u16/'
reject 's/valid(result.tag)/valid(result.words)/'
reject 's/update(0, 33u8)/update(0, 33u16)/'
reject 's/input == basis/input < basis/'
reject 's/ensures result.tag/requires result.tag/'
for edit in 's/s.words\[0\] = 4/s.words[0] = 5/' \
    's/; 2\]) {}/; 2]) { row[0] = 9; }/' \
    's/input == b"az"/input == b"a"/' \
    's/result.tag ==/result.tag !=/' \
    's/x\[0\] == 97/x[0] == 33/' \
    's/== amended(old(s)).words/!= amended(old(s)).words/' ; do
    sed "$edit" "$tmp/good" > "$tmp/edit"
    if cmp -s "$tmp/good" "$tmp/edit"; then fail "no edit $edit"; fi
    build "$tmp/edit"
    code=0
    "$tmp/app" > "$tmp/log" 2>&1 || code=$?
    [ "$code" = 101 ] || fail "$edit"
done
echo "Array models passed six traps and $count refusals."
