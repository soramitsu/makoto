#!/bin/sh
# Optional record and vector outcomes retain their element types, and
# proposals test the stated postcondition independently of the body.
set -eu
test "$#" = 2
seed=$1
checked=$2
ulimit -c 0
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-record-proposals.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$tmp/input" <<'MKT'
mod rows;
use rows::word;
fn main() {
    let row = word(7, 3);
    assert row == Some(rows::Entry { bits:7, width:3 });
}
#file rows
pub fn word(bits: u64, width: usize) -> Option<Entry> {
    if width == 0 { return None; }
    Some(Entry { bits:bits, width:width })
}
pub fn resize(row: Entry, width: usize) -> Option<Entry> {
    if width == 0 { return None; }
    Some(Entry { bits:row.bits, width:width })
}
pub fn extract(row: Entry) -> Option<u64> {
    if row.width == 0 { return None; }
    Some(row.bits)
}
pub fn pair(bits: u32) -> Option<Vec<u32>> {
    if bits == 0 { return None; }
    let mut out: Vec<u32> = vec_new();
    let ok = vec_try_reserve(&mut out,2);
    if !ok { return None; }
    vec_push(&mut out,bits);
    vec_push(&mut out,u32::MAX);
    Some(out)
}
pub fn empty(data: &[u8]) -> Option<Vec<u8>> {
    if data.len() == 0 { return None; }
    let out: Vec<u8> = vec_new();
    Some(out)
}
#spec rows
#[derive(Copy)]
pub struct Entry { pub bits: u64, pub width: usize }
pub fn word(bits: u64, width: usize) -> Option<Entry>
    ensures match result {
        Some(w) => width != 0 && w.bits == bits && w.width == width,
        None => true,
    };
pub fn resize(row: Entry, width: usize) -> Option<Entry>
    ensures match result {
        Some(w) => width != 0 && w.bits == row.bits && w.width == width,
        None => width == 0,
    };
pub fn extract(row: Entry) -> Option<u64>
    ensures match result { Some(n) => n == row.bits && row.width > 0, None => true, };
pub fn pair(bits: u32) -> Option<Vec<u32>> uses alloc
    ensures bits == 0 ==> result == None
    ensures match result {
        Some(words) => words.len() == 2 && words[0] == bits && words[1] == u32::MAX,
        None => true,
    };
example word(7,3) admits None;
example word(7,3) admits Some(Entry { bits:7, width:3 });
example word(8,4) forbids Some(Entry { bits:8, width:3 });
example resize(Entry { bits:2, width:3 },5) admits Some(Entry { bits:2, width:5 });
example resize(Entry { bits:2, width:3 },5) forbids None;
example extract(Entry { bits:3, width:0 }) forbids Some(3);
example extract(Entry { bits:u64::MAX, width:64 }) admits Some(u64::MAX);
example pair(0xabcdef) admits Some([0xabcdef,u32::MAX]);
example pair(0) admits None;
example pair(12) forbids Some([]);
example pair(0) forbids Some([0,u32::MAX]);
pub fn empty(data: &[u8]) -> Option<Vec<u8>> uses alloc
    ensures data.len() == 0 ==> result == None
    ensures data.len() != 0 ==> result != None;
example empty([]) admits None;
example empty([8]) admits Some([]);
example empty([1,2]) forbids None;
example empty([]) forbids Some([]);
MKT
build() {
    "$1" < "$2" > "$tmp/code.c"
    set -- -std=c11 -Werror=return-type -Werror=incompatible-pointer-types
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" "$tmp/code.c" -o "$tmp/run"
    "$tmp/run"
}
tests() {
    set -- -std=c11 -Werror=return-type -Werror=incompatible-pointer-types
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" -DMAKOTO_TEST -DMAKOTO_REQUIRE_ALL_EXAMPLES "$tmp/code.c" -o "$tmp/tests"
}
change() {
    sed "$1" "$tmp/input" > "$tmp/edited"
    if cmp -s "$tmp/input" "$tmp/edited"; then exit 1; fi
}
build "$seed" "$tmp/input"
if grep -q '^m_bool admitted=1;' "$tmp/code.c"; then exit 1; fi
build "$checked" "$tmp/input"
test "$(grep -c '^m_bool admitted=1;' "$tmp/code.c")" = 15
tests
"$tmp/tests"
for edit in 's/pair(0xabcdef)/pair(true)/' \
    's/\[0xabcdef,u32::MAX\]/[0xabcdef,u64::MAX]/' \
    's/\[0xabcdef,u32::MAX\]/[0xabcdef,4294967296]/' \
    's/word(7,3) admits/word(7) admits/' \
    's/word(7,3) admits/word(7,true) admits/' \
    's/bits:8, width:3/bits:true, width:3/' \
    's/bits:8, width:3/bits:8, missing:3/' \
    's/bits:8, width:3/bits:8/' \
    's/bits:2, width:3/bits:2, width:false/' \
    's/forbids Some(3)/forbids Some(true)/'; do
    change "$edit"
    rc=0
    "$checked" < "$tmp/edited" > "$tmp/rejected.c" 2> "$tmp/err" || rc=$?
    if [ "$rc" != 1 ] || ! grep -q '^#error Makoto translation failed' "$tmp/rejected.c"; then
        echo "Unexpected rejection status for $edit ($rc)" >&2
        exit 1
    fi
done
for edit in 's/word(7,3) admits None/word(7,3) forbids None/' \
    's/word(8,4) forbids/word(8,4) admits/' \
    's/bits:2, width:5/bits:2, width:4/' \
    's/forbids Some(3)/admits Some(3)/' \
    's/0xabcdef,u32::MAX/0xabcdef,1/' \
    's/pair(12) forbids/pair(12) admits/' \
    's/pair(0) forbids/pair(0) admits/' \
    's/empty(\[\]) admits/empty([]) forbids/' \
    's/empty(\[8\]) admits/empty([8]) forbids/' \
    's/empty(\[1,2\]) forbids/empty([1,2]) admits/'; do
    change "$edit"
    "$checked" < "$tmp/edited" > "$tmp/code.c"
    tests
    rc=0
    "$tmp/tests" > "$tmp/out" 2> "$tmp/err" || rc=$?
    test "$rc" = 101
    grep -qx 'Makoto runtime check failed' "$tmp/err"
done
echo 'Optional payloads passed 15 proposals, ten refusals and ten traps.'
