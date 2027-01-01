#!/bin/sh
# A model value on the left must check the full width of a borrowed
# fixed-array argument. Exercise the same comparisons on a match payload.
set -eu
regular=$1
checked=$2
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-model-loans.XXXXXXXX")
trap 'rm -r "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { echo "Model loan comparison failed ($1)" >&2; exit 1; }
cat > "$tmp/input" <<'MKT'
mod sample;
fn main() {
    let bytes = [5u8, 7];
    let words = [23u32, 31];
    let mut halves = [17u16, 18];
    let mut wide = [8u64, 10];
    sample::test(&bytes, &words, &mut halves, &mut wide);
    let row = sample::load(&bytes);
    assert row != None;
}
#file sample
pub fn test(bytes: &[u8; 2], words: &[u32; 2], halves: &mut [u16; 2], wide: &mut [u64; 2]) {}
pub fn load(current: &[u8; 2]) -> Option<Frame> {
    Some(Frame { id: [5u8, 7] })
}
#spec sample
#[derive(Copy)]
pub struct Frame { id: [u8; 2] }
spec fn tag(frame: Frame) -> [u8; 2] { frame.id }
spec fn octets() -> [u8; 2] { [5u8, 7] }
spec fn pair() -> [u32; 2] { [23u32, 31] }
spec fn small() -> [u16; 2] { [17u16, 18] }
spec fn large() -> [u64; 2] { [8u64, 10] }
pub fn test(bytes: &[u8; 2], words: &[u32; 2], halves: &mut [u16; 2], wide: &mut [u64; 2])
    ensures octets() == bytes && pair() == words
    ensures small() == halves && !(large() != wide);
pub fn load(current: &[u8; 2]) -> Option<Frame>
    ensures match result {
        Some(row) => tag(row) == current,
        None => false,
    };
MKT
build() {
    "$1" < "$2" > "$tmp/test.c" || fail "compile $2"
    set -- -std=c11 -Werror=return-type -O1
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" "$tmp/test.c" -o "$tmp/test"
}
mutate() {
    sed "$1" "$tmp/input" > "$tmp/bad"
    if cmp -s "$tmp/input" "$tmp/bad"; then fail "missing $1"; fi
}
for tool in "$regular" "$checked"; do
    build "$tool" "$tmp/input"
    "$tmp/test" || fail runtime
done
for change in 's/octets() == bytes/octets() != bytes/' \
    's/pair() == words/pair() != words/' \
    's/small() == halves/small() != halves/' \
    's/large() != wide/large() == wide/' \
    's/tag(row) == current/tag(row) != current/'
do
    mutate "$change"
    build "$checked" "$tmp/bad"
    rc=0
    "$tmp/test" >"$tmp/out" 2>"$tmp/log" || rc=$?
    [ "$rc" -eq 101 ] || fail "$change"
    grep -q 'Makoto runtime check failed' "$tmp/log" || fail "trap $change"
done
for change in 's/octets() == bytes/octets() == words/' \
    's/small() == halves/small() == wide/' \
    's/pair() == words/pair() == bytes/' \
    's/octets() == bytes/octets() < bytes/' \
    's/large() != wide/large() <= wide/' \
    's/tag(row) == current/tag(row) == missing/' \
    's/octets() -> \[u8; 2\] { \[5u8, 7\]/octets() -> [u8; 1] { [5u8]/' \
    's/pair() -> \[u32; 2\] { \[23u32, 31\]/pair() -> [u32; 1] { [23u32]/'
do
    mutate "$change"
    rc=0
    "$checked" < "$tmp/bad" > "$tmp/bad.c" 2> "$tmp/log" || rc=$?
    [ "$rc" -eq 1 ] || fail "$change"
done
echo 'Fixed-array loans passed both modes, five traps and eight refusals.'
