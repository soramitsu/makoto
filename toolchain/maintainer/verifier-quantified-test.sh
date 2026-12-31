#!/bin/sh
# Extract the actual verifier functions before loan lifting, so the
# identity is independent of unrelated offsets in the full source.
set -eu
if [ "$#" -lt 2 ] || [ "$#" -gt 3 ]; then
    echo "usage: $0 BIN LIFT_LOANS [NEW_PACKAGE]" >&2
    exit 2
fi
bin=$1
lift=$2
here=$(CDPATH='' cd "$(dirname "$0")/.." && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-quantified.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
pkg=${3:-$work/pkg}
mkdir "$pkg"
mkdir "$pkg/src"
cp "$here/Kamotsu.toml" "$here/Kotowari.toml" "$pkg/"
sed '/^\/\/ Only ENOENT/,$d' "$here/tools/files.mkt" > "$pkg/src/files.mkt"
sed '/^pub fn argument_absent/,$d' "$here/tools/files.spec.mkt" > "$pkg/src/files.spec.mkt"
sed -n '/^pub fn put_decimal(/,/^}/p' "$here/tools/files.mkt" >> "$pkg/src/files.mkt"
sed -n '/^pub fn put_decimal(/,$p' "$here/tools/files.spec.mkt" >> "$pkg/src/files.spec.mkt"
sed -n '/^pub fn witness_unsigned(/,/^}/p' "$here/tools/witness.mkt" > "$pkg/src/witness.mkt"
sed -n '/^pub fn witness_unsigned(/,/^example witness_unsigned(.*forbids/p' "$here/tools/witness.spec.mkt" > "$pkg/src/witness.spec.mkt"
{
    echo 'mod files;'
    echo 'mod witness;'
    echo 'use files::bytes_equal;'
    echo 'use files::append_bytes;'
    echo 'use files::put_decimal;'
    echo 'use witness::witness_unsigned;'
    sed -n '/^fn q_digit(/p' "$here/tools/quantified.mkt"
    for name in matches find_text name_end atom_end local_name replace \
        quantified_at split_quantifier endpoint finite_into congruence \
        positive_arm specialize scan_shape fold_text decimal_literal \
        count_literal branch_body choice_parts proposition; do
        sed -n "/^fn $name(/,/^}/p" "$here/tools/quantified.mkt"
    done
    echo 'fn main() {}'
} > "$work/group"
"$lift" < "$work/group" > "$pkg/src/main.mkt"
"$bin/makoto-package" source "$pkg" > "$work/source"
"$bin/makoto-derive" inventory-full "$work/source" > "$work/archive"
if command -v sha256sum >/dev/null 2>&1; then
    hash=$(sha256sum < "$work/archive")
else
    hash=$(shasum -a 256 < "$work/archive")
fi
test "${hash%% *}" = 5ac676e0a76364a64dd335ef50e667baebfd77514709b9fca86ea7f0c02a9f41
for edit in '/invariant 0 < depth/d' \
    '/invariant start <= p && p <= s.len()/d' \
    '/if end_a > s.len()/d' \
    's/ || n > 8//' \
    '/if left >= left_end/d' \
    's/ || end == 0//' \
    's/if lo >= hi || hi > s.len() || !bytes_equal/if !bytes_equal/' \
    's/ || names\[6\] > s.len() as u64//' \
    's/1844674407370955161 {/1844674407370955162 {/' \
    '/if add > 18446744073709551615u64/d' \
    '/if q >= rest/d' \
    's/end > s.len() || !matches/!matches/' \
    's/= parts\[0\] >= parts\[1\];/= false;/' \
    's/= yes.len() > 65535 - cond.len();/= false;/'
do
    sed "$edit" "$work/source" > "$work/fault"
    if cmp -s "$work/source" "$work/fault"; then echo "Mutation absent $edit" >&2; exit 1; fi
    rc=0
    "$bin/makoto-derive" inventory-full "$work/fault" > "$work/bad" 2> "$work/err" || rc=$?
    test "$rc" = 1
    test ! -s "$work/bad"
    grep -q '^Cannot establish main::' "$work/err"
done
sed '/^fn main() {}/,$d' "$work/source" > "$work/run"
cat >> "$work/run" <<'MKT'
fn main() uses alloc {
    let mut specialized: Vec<u8> = vec_new();
    let scope = b"\xe2\x88\x80 b0 : Int, ((b0 = b01) \xe2\x88\xa7 (z1 = b0))";
    let substituted = specialize(&scope, b"(5 : Int)", false, &mut specialized);
    let capture_free = bytes_equal(&specialized, b"(((5 : Int) = x997_b01) \xe2\x88\xa7 (x997_z1 = (5 : Int)))");
    assert substituted && capture_free;
    let nested = b"\xe2\x88\x80 b0 : Int, (\xe2\x88\x80 b1 : Int, (b1 = b0))";
    let mut rejected: Vec<u8> = vec_new();
    let hidden = specialize(&nested, b"x", false, &mut rejected);
    assert !hidden && rejected.len() == 0;
    let left = b"(\xe2\x88\x80 b0 : Int, (b0 = x)) \xe2\x86\x92 (x = y)";
    let mut premise: Vec<u8> = vec_new();
    let discarded = specialize(&left, b"x", true, &mut premise);
    let harmless = bytes_equal(&premise, b"True");
    assert discarded && harmless;
    let range = b"\xe2\x88\x80 b0 : Int, (((0 : Int) \xe2\x89\xa4 b0) \xe2\x88\xa7 (b0 < (2 : Int))) \xe2\x86\x92 (b0 = b0)";
    let mut parts: [u64; 4] = [0; 4];
    let split = split_quantifier(&range, 0, &mut parts);
    let mut expansion: Vec<u8> = vec_new();
    let expanded = finite_into(&range, 0, &parts, false, &mut expansion);
    let zero = find_text(&expansion, 0, b"((0 : Int) = (0 : Int))");
    let one = find_text(&expansion, 0, b"((1 : Int) = (1 : Int))");
    let two = find_text(&expansion, 0, b"((2 : Int) = (2 : Int))");
    assert split && expanded && zero < one && one < expansion.len() && two == expansion.len();
    parts[3] = range.len() as u64 + 1;
    let overrun = finite_into(&range, 0, &parts, false, &mut rejected);
    assert !overrun && rejected.len() == 0;
    let mut equalities: Vec<u8> = vec_new();
    let related = congruence(b"f x y f u v", 0, 5, 6, 11, false, &mut equalities);
    let paired = bytes_equal(&equalities, b"((x = u) \xe2\x88\xa7 (y = v))");
    assert related && paired;
    let sparse = congruence(b"f x y f u v", 0, 5, 6, 11, true, &mut rejected);
    let different = congruence(b"f x g y", 0, 3, 4, 7, false, &mut rejected);
    let beyond = congruence(b"f x f y", 0, 3, 4, 8, false, &mut rejected);
    assert !sparse && !different && !beyond && rejected.len() == 0;
    let high = b"(18446744073709551615 : Int)";
    let mut digits: Vec<u8> = vec_new();
    let counted = count_literal(&high, 0, high.len(), &mut digits);
    let twenty = bytes_equal(&digits, b"(20 : Int)");
    assert counted && twenty;
    let huge = b"(18446744073709551616 : Int)";
    let overflow = count_literal(&huge, 0, huge.len(), &mut rejected);
    assert !overflow && rejected.len() == 0;
    let decimal = b"([(52 : Int), (50 : Int)] : List Int) (0 : Int) (2 : Int)";
    let mut spans: [u64; 12] = [0; 12];
    let end = scan_shape(&decimal, 0, b"A B C", &mut spans);
    let mut folded: Vec<u8> = vec_new();
    let converted = decimal_literal(&decimal, &spans, &mut folded);
    let exact = bytes_equal(&folded, b"(42 : Int)");
    assert end == decimal.len() && converted && exact;
    spans[8] = 18446744073709551615;
    let invalid = decimal_literal(&decimal, &spans, &mut rejected);
    assert !invalid && rejected.len() == 0;
    let choice = b"if c0 : (x = y) then True else False";
    let mut condition: Vec<u8> = vec_new();
    let reduced = proposition(&choice, 16, &mut condition);
    let correct = bytes_equal(&condition, b"(x = y) \xe2\x88\xa8 (False)");
    assert reduced && correct;
    let exhausted = proposition(&choice, 1, &mut rejected);
    let malformed = proposition(b"if c0 : (x = y) then True else", 16, &mut rejected);
    assert !exhausted && !malformed && rejected.len() == 0;
}
MKT
sed -n '/^#file files/,$p' "$work/source" >> "$work/run"
for tool in makoto-seed makoto-checked; do
    "$bin/$tool" < "$work/run" > "$work/run.c"
    set -- -std=c11 -Werror=return-type -O1
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" "$work/run.c" -o "$work/program"
    "$work/program"
done
echo 'Matched 493 quantified goals, rejected fourteen mutations and ran thirteen assertions in both modes.'

