#!/bin/sh
# The range contract on type_code_in cannot distinguish individual
# spellings. Check their actual parser results with both compilers.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
seed=$1
checked=$2
src=${3:-"$here/src"}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-row-type.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cat > "$tmp/input" <<'MKT'
mod symbols;
mod tokens;
mod number;
mod emit;
mod lex;
use symbols::type_code_in;
fn main() uses io {
    let empty: [u64; 1] = [0];
    assert type_code_in(&empty[0..0], b"&[Vec<u8>]", 0) == 63;
    assert type_code_in(&empty[0..0], b"&mut [Vec<u8>]", 0) != 63;
    assert type_code_in(&empty[0..0], b"&[Vec<u16>]", 0) != 63;
    assert type_code_in(&empty[0..0], b"Vec<u32>", 0) == 64;
    assert type_code_in(&empty[0..0], b"Option<Vec<u32>>", 0) == 65;
    assert type_code_in(&empty[0..0], b"Option<Vec<u64>>", 0) == 96;
    assert type_code_in(&empty[0..0], b"Option<Vec<u32>>", 0) != 96;
    assert type_code_in(&empty[0..0], b"Option<Vec<Vec<u8>>>", 0) == 2900000015;
    assert type_code_in(&empty[0..0], b"Option<Vec<Vec<u8> >>", 0) == 2900000015;
    assert type_code_in(&empty[0..0], b"Option<Vec<Vec<u32>>>", 0) != 2900000015;
    print_str("ok");
}
MKT
for module in symbols tokens number emit lex; do
    printf '\n#file %s\n' "$module" >> "$tmp/input"
    cat "$src/$module.mkt" >> "$tmp/input"
done
for module in symbols tokens number emit lex; do
    printf '\n#spec %s\n' "$module" >> "$tmp/input"
    cat "$src/$module.spec.mkt" >> "$tmp/input"
done
for compiler in "$seed" "$checked"; do
    "$compiler" < "$tmp/input" > "$tmp/program.c"
    "${CC:-cc}" -std=c11 -Werror=incompatible-pointer-types -Werror=return-type "$tmp/program.c" -o "$tmp/program"
    [ "$("$tmp/program")" = ok ]
done
echo 'Checked row borrows, vector widths and option tags in both parsers.'
