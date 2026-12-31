#!/bin/sh
# Check the complete declaration translator with its public contracts. The
# package uses only the in-memory file helpers and a loan-lifted copy of
# the installed source. Pin all regenerated statements, including examples.
set -eu
if [ "$#" -lt 2 ] || [ "$#" -gt 3 ]; then
    echo "usage: $0 BIN LIFT_LOANS [NEW_PACKAGE]" >&2
    exit 2
fi
bin=$1
lift=$2
here=$(CDPATH='' cd "$(dirname "$0")/.." && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-declaration-context.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
pkg=${3:-$work/pkg}
mkdir "$pkg"
mkdir "$pkg/src"
cp "$here/Kamotsu.toml" "$here/Kotowari.toml" "$pkg/"
for name in lex number tokens; do
    cp "$here/src/$name.mkt" "$here/src/$name.spec.mkt" "$pkg/src/"
done
sed '/^use files::read_file;/d' "$here/tools/examples.mkt" > "$pkg/src/examples.mkt"
cp "$here/tools/examples.spec.mkt" "$pkg/src/"
sed '/^\/\/ Only ENOENT/,/^pub fn put_decimal/{ /^pub fn put_decimal/!d; }' "$here/tools/files.mkt" > "$pkg/src/files.mkt"
sed '/^pub fn argument_absent/,/^pub fn put_decimal/{ /^pub fn put_decimal/!d; }' "$here/tools/files.spec.mkt" > "$pkg/src/files.spec.mkt"
{
    for name in declarations examples files lex number tokens; do
        echo "mod $name;"
    done
    echo 'fn main() {}'
} > "$pkg/src/main.mkt"
"$lift" < "$here/tools/declarations.mkt" > "$pkg/src/declarations.mkt"
cp "$here/tools/declarations.spec.mkt" "$pkg/src/"
"$bin/makoto-package" source "$pkg" > "$work/source"
"$bin/makoto-derive" inventory-full "$work/source" > "$work/archive"
if command -v sha256sum >/dev/null 2>&1; then
    hash=$(sha256sum < "$work/archive")
else
    hash=$(shasum -a 256 < "$work/archive")
fi
test "${hash%% *}" = 715d9e9fba84fcf313be66bef4dc31a9f314345a414293d96e5990b35696f716
for edit in 's/if p <= previous_p { return s.len(); }/if p < previous_p { return s.len(); }/' \
    's/{ return 30; }/{ return 11; }/' \
    's/ = start < stop;/ = start != stop;/' \
    '/invariant n <= p$/d' \
    's/payload.len() - p > 2/payload.len() - p > 1/' \
    's/if ty < 128 { return false; }/if ty < 127 { return false; }/' \
    '/invariant i <= 125$/d' \
    's/if count > 205 {/if count > 208 {/' \
    '/invariant n <= i /d' \
    's/if env.len() > 18446744073709551615 - s.len()/if env.len() > 18446744073709551615/' \
    's/n > 18446744073709551612 {/n > 18446744073709551613 {/' \
    's/if i > 205 { return false; }/if i > 206 { return false; }/' \
    's/ = offset >= s.len();/ = offset != s.len();/'
do
    sed "$edit" "$work/source" > "$work/fault"
    if cmp -s "$work/source" "$work/fault"; then echo "Mutation absent $edit" >&2; exit 1; fi
    rc=0
    "$bin/makoto-derive" inventory-full "$work/fault" > "$work/bad" 2> "$work/err" || rc=$?
    test "$rc" = 1
    test ! -s "$work/bad"
    grep -q '^Cannot establish declarations::' "$work/err"
done
# Mixed mutable parameters require both an incoming and an outgoing value.
for edit in '/^example der_domain(/s/0u64; 208/0u64; 207/' \
    '/^example lemma_arguments(/s/0u64; 208/0u64; 209/' \
    '/^example der_domain(/s/\[\] => \[\]/[]/' \
    '/^example lemma_arguments(/s/\[\] => \[\]/[]/'
do
    sed "$edit" "$work/source" > "$work/fault"
    if cmp -s "$work/source" "$work/fault"; then echo "Mutation absent $edit" >&2; exit 1; fi
    rc=0
    "$bin/makoto-derive" inventory-full "$work/fault" > "$work/bad" 2> "$work/err" || rc=$?
    test "$rc" = 1
    test ! -s "$work/bad"
    grep -q '^Cannot generate statement inventory' "$work/err"
done
sed '/^fn main() {}/,$d' "$work/source" > "$work/run"
cat >> "$work/run" <<'MKT'
use files::bytes_equal;
use declarations::der_record;
use declarations::der_record_literal;
use declarations::der_definitions;
use declarations::der_parameters;
use declarations::der_domain;
use declarations::der_slice_kind;
use declarations::der_array_name;
use declarations::der_accesses;
use declarations::der_declaration;
use declarations::der_clause_end;
use declarations::der_predicate;
fn main() uses alloc {
    let record = b"mod bag; struct Pair { pub left: usize, right: usize, } Pair { left: 2, right: 7 }";
    let mut def: Vec<u8> = vec_new();
    let mut lit: Vec<u8> = vec_new();
    let pos = der_record(&record);
    let defined = der_definitions(&record, &mut def);
    let consumed = der_record_literal(&record, 56, &mut lit);
    let exact = bytes_equal(&lit, b"({ f_left := (2 : Int), f_right := (7 : Int) } : MakotoPkg.m_bag.T_Pair)");
    assert pos == 16 && defined && def.len() > 0 && consumed == record.len() && exact;
    let dup = b"mod bag; struct Pair { left: usize, left: usize, }";
    let mut scratch: Vec<u8> = vec_new();
    let unique = der_definitions(&dup, &mut scratch);
    assert !unique;
    let words = der_slice_kind(11, 2);
    let bytes = der_slice_kind(7, 2);
    let archive = der_slice_kind(11, 0);
    let wide = der_slice_kind(19, 3);
    assert words == 30 && bytes == 18 && archive == 11 && wide == 14;
    let mut table: [u64; 208] = [0; 208];
    let code = b"find(buf: &[u8], i: usize) -> u8 requires i < buf.len() ensures result == buf[i];";
    let params = der_parameters(&code, 0, code.len() - 1, 11, &mut table);
    assert params && table[0] == 13 && table[2] == 10 && table[4] == 5 && table[7] == 17;
    let mut vars: Vec<u8> = vec_new();
    let mut facts: Vec<u8> = vec_new();
    let mut data: Vec<u8> = vec_new();
    let count = der_domain(&code, &mut table, &mut data, &mut vars, &mut facts, 0);
    assert count == 3 && table[6] == code.len() as u64 && vars.len() > 0 && facts.len() > 0;
    let mut label: Vec<u8> = vec_new();
    let access = der_array_name(&code, &table, &data, code.len() - 7, false, &mut label);
    let same = bytes_equal(&label, b"x0_buf");
    assert access && same;
    let mut goals: Vec<u8> = vec_new();
    let index = der_declaration(&code, b"bag::find", 0, code.len() - 1, &mut goals, 0, 11);
    assert index == 2 && goals.len() > 0;
    let mut negative: Vec<u8> = vec_new();
    let mut short: [u64; 4] = [0; 4];
    let tiny = der_predicate(b"result", &short, b"", 0, 6, &mut negative);
    let malformed = der_array_name(b"result", &short, b"", 0, false, &mut negative);
    assert !tiny && !malformed && negative.len() == 0;
    table[2] = 18446744073709551615;
    let out_of_range = der_domain(&code, &mut table, &mut data, &mut vars, &mut facts, 0);
    let high = der_array_name(b"result", &table, b"", 0, false, &mut negative);
    assert out_of_range == 0 && !high && negative.len() == 0;
    table[2] = 10;
    table[12] = 1;
    let low = der_array_name(b"result", &table, b"", 0, false, &mut negative);
    let stalled = der_clause_end(b"x", 1, 3);
    assert !low && stalled == 1 && negative.len() == 0;
    let exhausted = der_accesses(&code, &table, &data, code.len() - 7, code.len() - 1, b"", &vars, &facts, 18446744073709551615, 1, 64, &mut negative);
    assert exhausted == 0 && negative.len() == 0;
}
MKT
sed -n '/^#file declarations/,$p' "$work/source" >> "$work/run"
for tool in makoto-seed makoto-checked; do
    "$bin/$tool" < "$work/run" > "$work/run.c"
    set -- -std=c11 -Werror=return-type -O1
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" "$work/run.c" -o "$work/program"
    "$work/program"
done
echo 'Matched 2,942 goals including 1,220 from declarations, rejected thirteen proof mutations and four malformed examples, and ran eleven assertions in both modes.'


