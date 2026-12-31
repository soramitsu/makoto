#!/bin/sh
# Field totals and public tables retain their declared scalar widths.
set -eu
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-field-totals.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { echo "Field totals failed ($1)" >&2; exit 1; }
cat > "$tmp/input" <<'MKT'
mod tables;
use tables::WORDS;
#[derive(Copy)]
struct Span { indices: [usize; 2], last: u64, small: u8, medium: u16, top: u32 }
const LIMIT: u64 = u64::MAX - 1;
const ORIGINAL: Span = Span {
    indices: [4usize, 8], last: u64::MAX - 1, small: u8::MAX - 2u8,
    medium: 1u16 + 5 - 6, top: u32::MIN + 1
};
fn main() {
    let s: Span = ORIGINAL;
    let row: [u64; 2] = WORDS;
    let next_row: [u64; 2] = tables::WORDS;
    assert row[0] == 9 && row[1] == next_row[1];
    assert s.indices[0] == 4 && s.indices[1] == 8;
    assert s.last == LIMIT && LIMIT == 18446744073709551614u64;
    assert s.small == 253 && s.medium == 0 && s.top == 1;
}
#file tables
pub const WORDS: [u64; 2] = [9, 10];
MKT
reject() {
    sed "$1" "$tmp/input" > "$tmp/changed"
    if cmp -s "$tmp/input" "$tmp/changed"; then fail "$1 absent"; fi
    rc=0
    "$compiler" < "$tmp/changed" > "$tmp/refusal.c" 2> "$tmp/err" || rc=$?
    [ "$rc" -eq 1 ] && [ -s "$tmp/err" ] || fail "$1"
    count=$((count+1))
}
for compiler in "$1" "$2"; do
    "$compiler" < "$tmp/input" > "$tmp/source.c"
    set -- -std=c11 -Werror=return-type -Werror=incompatible-pointer-types
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" "$tmp/source.c" -o "$tmp/exec"
    "$tmp/exec"
    count=0
    reject 's/u64::MAX - 1/u64::MAX + 1 - 2/'
    reject 's/last: u64::MAX/last: u32::MAX/'
    reject 's/last: u64::MAX/last: 18446744073709551616/'
    reject 's/last: u64::MAX/last: u64::MIN/'
    reject 's/small: u8::MAX/small: 256/'
    reject 's/u8::MAX - 2u8/u8::MAX + 1 - 3/'
    reject 's/u8::MAX - 2u8/u8::MAX - 2usize/'
    reject 's/1u16 + 5 - 6/65535 + 1 - 1/'
    reject 's/1u16 + 5 - 6/0 - 1 + 1/'
    reject 's/1u16 + 5 - 6/1u16 + u64::MIN/'
    reject 's/1u16 + 5 - 6/1u16 +/'
    reject 's/1u16 + 5 - 6/1u16; 5/'
    reject 's/u32::MIN + 1/u32::OTHER + 1/'
    reject 's/u32::MIN + 1/u32::MAX + 1/'
    reject 's/4usize, 8/4u64, 8/'
    reject 's/4usize, 8/4usize/'
    reject 's/4usize, 8/4usize, 8, 12/'
    reject 's/pub const WORDS/const WORDS/'
    reject 's/\[9, 10\]/[9u32, 10]/'
    reject 's/\[9, 10\]/[9, 10, 11]/'
    reject 's/\[9, 10\]/[9]/'
    reject 's/pub const WORDS/pub const WORDS: u64 = 5; pub const WORDS/'
done
echo "Field totals and public tables passed both modes and $count refusals."
