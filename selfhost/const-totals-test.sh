#!/bin/sh
set -eu
seed=$1
checked=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-const-totals.XXXXXXXX")
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
fail() { printf 'Unsigned constant check failed (%s)\n' "$1" >&2; exit 1; }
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
mod sizes;
use sizes::TOTAL;
const WIDTH: usize = 1usize + 2 - 1;
const HIGH: u64 = 0xffff_ffff_ffff_fffe + 1u64;
const DATA: u16 = 65535u16 - 1 + 0b1;
const COUNT: u32 = 0xffffffff - 0o17 + 1;
const ZERO: u8 = 255u8 - 255;
const UNUSED: u8 = 1 + 2;
const TABLE: [u8; 2] = [0, 9];
fn visit(s: &mut [u8]) -> usize {
    s[0] = 7;
    s.len()
}
fn main() uses alloc {
    let label = b"old";
    assert label[0] == 111;
    let label = b"new";
    assert label[0] == 110;
    let amount = visit(&mut scratch_bytes(WIDTH));
    assert amount == WIDTH;
    let mut row: [u8; WIDTH] = [0; WIDTH];
    row[1] = ZERO + 9;
    assert row.len() == 2 && row[1] == 9;
    assert row == TABLE;
    let mut i: usize = 0;
    i += 1;
    let mut i: usize = i + 1;
    assert i == 2;
    i -= 1;
    row[i] = 7;
    assert row != TABLE;
    assert HIGH == u64::MAX;
    assert DATA == 65535 && COUNT == 4294967281;
    assert ZERO == 0 && TOTAL == 580;
}
#file sizes
fn empty() {}
#spec sizes
pub const TOTAL: u64 = 512 + 4 + 64;
MKT
for tool in "$seed" "$checked"; do
    build "$tool" "$work/main.mkt"
    "$work/test"
done
reject 's/UNUSED: u8 = 1 + 2/UNUSED: u8 = 255 + 1 - 1/'
reject 's/UNUSED: u8 = 1 + 2/UNUSED: u8 = 1 - 2 + 1/'
reject 's/UNUSED: u8 = 1 + 2/UNUSED: u8 = 1 + 2u16/'
reject 's/UNUSED: u8 = 1 + 2/UNUSED: u8 = 1 + 2 +/'
reject 's/UNUSED: u8 = 1 + 2/UNUSED: u8 = 1 + -1/'
reject 's/UNUSED: u8 = 1 + 2/UNUSED: u8 = 1 + true/'
reject 's/fffe + 1u64/ffff + 1u64/'
reject 's/65535u16 - 1/65535u16 + 1/'
reject 's/0xffffffff -/0xffffffff +/'
reject 's/255u8 - 255/255u8 - 256/'
reject 's/1usize + 2 - 1/1usize + 2 - 4/'
reject 's/1usize + 2 - 1/65535usize + 1/'
reject 's/512 + 4 + 64/512 + 4 + 64u32/'
reject 's/512 + 4 + 64/512 + unknown/'
reject 's/TABLE: \[u8; 2\] = \[0, 9\]/TABLE: [u8; 1] = [0]/'
reject 's/TABLE: \[u8; 2\]/TABLE: [u16; 2]/'
reject 's/let mut i: usize = i + 1;/let i: usize = i + 1;/'
reject 's/let mut i: usize = i + 1;/let mut i: u32 = 0;/'
reject 's/let mut i: usize = i + 1;/let mut i = 1usize;/'
reject 's/let mut i: usize = 0;/let mut i = 0usize;/'
reject 's/scratch_bytes(WIDTH)/scratch_bytes(COUNT)/'
reject 's/scratch_bytes(WIDTH)/scratch_bytes(bogus)/'
reject 's/let amount =/let WIDTH: usize = 2; let amount =/'
reject 's/let amount =/let n: usize = 2; let amount =/;s/scratch_bytes(WIDTH)/scratch_bytes(n)/'
reject 's/1usize + 2 - 1/67108864usize + 1/'
reject 's/fn main() uses alloc/fn main() uses io/'
reject 's/let label = b"new";/let label = b"new"; label[0] = 3;/'
reject 's/let label = b"new";/let label: \&[u8] = \&label;/'
printf 'Unsigned constants, table equality, scoped reuse, scratch buffers and 28 refusals passed.\n'
