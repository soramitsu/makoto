#!/bin/sh
# Execute the Unicode tables with their original companion, then exercise
# constant scope, checked indexing and conditional initialization.
set -eu
compiler=${1:?supply the path to the Makoto bootstrap compiler}
here=$(dirname "$0")
src=${2:-"$here/../libraries/serde_urlencoded/src"}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-extra.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM

run() {
    "$compiler" > "$tmp/program.c"
    "${CC:-cc}" -std=c11 -O2 "$tmp/program.c" -o "$tmp/program"
    code=0
    "$tmp/program" > "$tmp/out" 2> "$tmp/err" || code=$?
    if [ "$code" -ne "$2" ]; then
        cat "$tmp/err" >&2
        printf '%s returned %d, expected %d\n' "$1" "$code" "$2" >&2
        exit 1
    fi
}

reject() {
    code=0
    printf '%s\n' "$2" | "$compiler" > "$tmp/bad.c" 2> "$tmp/err" || code=$?
    if [ "$code" -ne 1 ]; then
        printf '%s expected compiler refusal, got status %d\n' "$1" "$code" >&2
        exit 1
    fi
}

cp "$here/tests/extra.mkt" "$tmp/main.mkt"
cp "$src/ue_tables.mkt" "$src/ue_tables.spec.mkt" "$tmp/"
sh "$here/input.sh" "$tmp" ue_tables > "$tmp/input.mkt"
run ue_tables 0 < "$tmp/input.mkt"

run constants 0 <<'MKT'
mod other;
const A: [u32; 3usize] = [0x1, 2u32, 4294967295,];
const BYTE: u8 = 255;
const WIDE: u64 = 18446744073709551615;
const MINIMUM: i64 = -9223372036854775808;
const NEG: i64 = -2;
const POS: i64 = 9223372036854775807;
fn main() {
    assert A.len() == 3 && A[0] == 1 && A[N] == 2 && A[N + 1] == 4294967295;
    assert other::first() == 42 && BYTE == 255 && WIDE == 18446744073709551615;
    assert MINIMUM + POS == -1 && NEG == -2;
    let mut x: u32 = if N == 1 { A[1] } else { A[3] };
    x += 1;
    let y: i64 = if x == 2 { POS + 1 } else { NEG };
    let ok: bool = if y == NEG { true } else { false };
    assert ok && x == 3;
}
const N: usize = 1;
#file other
const A: [u32; 1] = [42];
pub fn first() -> u32 { return A[0]; }
MKT
run bounds 101 <<'MKT'
const A: [u32; 1] = [1];
fn main() { let x: u32 = A[A.len()]; }
MKT

for bad in 'u8 = 256' 'u32 = 4294967296' 'u64 = 1u32' 'usize = -1' \
    'i64 = 9223372036854775808' 'i64 = -9223372036854775809' 'i64 = 1u64' \
    '[u32; 1] = []' '[u32; 1] = [1, 2]' '[u32; 2] = [1]' '[u32; 2] = [1 2]' \
    '[u32; 1] = [4294967296]' '[u32; 1] = [1u8]' '[u32; 1u32] = [1]'; do
    reject "$bad" "const C: $bad; fn main() {}"
done
table='const T: [u32; 1] = [1];'
reject duplicate "$table $table fn main() {}"
reject duplicate-companion "mod util; fn main() {} #file util $table #spec util const T: u32 = 1;"
reject private "mod util; fn main() { assert T[0] == 1; } #file util $table"
reject assign "$table fn main() { T[0] = 2; }"
reject bad-index "$table fn main() { let x: u32 = T[0u32]; }"
reject bad-result "$table fn main() { let x: u64 = T[0]; }"
reject bad-condition 'fn main() { let x: u32 = if 1 { 1 } else { 2 }; }'
reject bad-branch 'fn main() { let x: u32 = if true { 1 } else { false }; }'
reject missing-else 'fn main() { let x: u32 = if true { 1 }; }'
reject missing-semicolon 'fn main() { let x: u32 = if true { 1 } else { 2 } }'
run inferred 0 <<'MKT'
fn at_index(data: &[u8], reverse: bool) -> u8 {
    let i = if reverse { data.len() - 1 } else { 0 };
    data[i]
}
fn main() {
    let empty = b"";
    let bytes = b"AB";
    let list = [0u8, 1, 255];
    let dense = [0xFEu8; 513];
    let words = [4294967295u32; 3];
    let wide = [18446744073709551615u64; 2];
    let mut index = [99usize; 4];
    index[1] = 3;
    assert empty.len() == 0 && at_index(&bytes, true) == 66;
    assert at_index(&list, false) == 0 && at_index(&dense, true) == 254;
    assert index[0] == 99 && index[1] == 3 && index[3] == 99;
    assert words[2] == 4294967295 && wide[1] == 18446744073709551615;
}
MKT
run table-copy 0 <<'MKT'
const DATA: [u32; 3] = [123456, 4294967295, 7];
fn main() {
    let mut entries = DATA;
    let copy: [u32; 3] = DATA;
    entries[0] = 0;
    assert entries[0] == 0 && entries[1] == 4294967295 && entries[2] == 7;
    assert DATA[0] == 123456 && copy[0] == 123456;
}
MKT
reject table-size 'const T: [u32; 1] = [123]; fn main() { let a: [u32; 2] = T; }'
reject table-kind 'const T: [u32; 1] = [123]; fn main() { let a: [u8; 1] = T; }'
reject byte-overflow 'fn main() { let a: [u8; 3] = [256; 3]; }'
reject word-overflow 'fn main() { let a: [u32; 2] = [4294967296; 2]; }'
reject width 'fn main() { let a: [u8; 2] = [1u8; 3]; }'
reject wrong-type 'fn main() { let a: [u32; 2] = [1u8; 2]; }'
reject literal-write 'fn main() { let a = b"abc"; a[1] = 0; }'
reject literal-loan 'fn change(s: &mut [u8]) {} fn main() { let a = b"abc"; change(&mut a); }'
reject bad-arm 'fn main() { let a = b"abc"; let b = if true { a.len() } else { false }; }'
echo 'Unicode tables, typed initializers, literal slices and conditional arms passed'
