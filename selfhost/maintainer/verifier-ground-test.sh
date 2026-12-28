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
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-ground.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
pkg=${3:-$work/pkg}
mkdir "$pkg"
mkdir "$pkg/src"
cp "$here/Kamotsu.toml" "$here/Kotowari.toml" "$pkg/"
sed '/^\/\/ Only ENOENT/,$d' "$here/tools/files.mkt" > "$pkg/src/files.mkt"
sed '/^pub fn argument_absent/,$d' "$here/tools/files.spec.mkt" > "$pkg/src/files.spec.mkt"
sed -n '/^pub fn out_byte(/,/^}/p; /^pub fn out_text(/,/^}/p' "$here/tools/examples.mkt" > "$pkg/src/examples.mkt"
sed '/^pub fn ex_int(/,$d' "$here/tools/examples.spec.mkt" > "$pkg/src/examples.spec.mkt"
{
    echo 'mod files;'
    echo 'mod examples;'
    echo 'use examples::out_text;'
    echo 'use files::bytes_equal;'
    echo 'use files::append_bytes;'
    for name in equal_spans append_span scope_free term_end token_bytes u_symbol \
        balanced letters literal binary_kind infix unsigned_digits \
        typed_magnitude data_field data_projection data_list data_number \
        call_term predicate_safe predicate_value lookup_formula \
        boolean_value logical_value model_schema recurrence_kind \
        recurrence_result group_schema verdict enum_same list_byte \
        ground_list compare_spans ground_term ground_read ground_number \
        ground_atom checked_arms record_tag compare_records \
        mask_eval; do
        sed -n "/^fn $name(/,/^}/p" "$here/tools/abstracted.mkt"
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
test "${hash%% *}" = 4489463a1acdd7141bc096db3c34d127b384fdf164351d5403dac3ece9e1dcf9
for edit in '/invariant 0 < depth/d' \
    's/digit > 5 {/digit > 6 {/' \
    '/if size >= r as u64/d' \
    '/if index >= stop as u64/d' \
    '/if expected.len() >= defs.len() - f/d' \
    's/if scale >= 72057594037927936u64/if scale > 72057594037927936u64/' \
    '/if k >= stop as u64/d' \
    '/if reduced >= rest || groups >= 10/d' \
    '/invariant k <= size - start/d' \
    '/if rhs != 0 && lhs >/d' \
    's/past > tag || tag - past < 3/past + 3 > tag/' \
    '/invariant p < end/d' \
    '/invariant end <= defs.len()/d' \
    '/if acc > 18446744073709551615u64 - part/d'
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
    let mut limits: [u64; 2] = [100000; 2];
    let mut out: [u64; 2] = [0; 2];
    let exact = b"((4294967295 : Int) * (4294967297 : Int))";
    let maximum = ground_number(&exact, 0, exact.len(), b"", 32, &mut limits, &mut out);
    assert maximum && out[0] == 18446744073709551615 && out[1] == 0;
    let large = b"((4294967296 : Int) * (4294967296 : Int))";
    let overflow = ground_number(&large, 0, large.len(), b"", 32, &mut limits, &mut out);
    let zero = b"((18446744073709551615 : Int) * (0 : Int))";
    let cleared = ground_number(&zero, 0, zero.len(), b"", 32, &mut limits, &mut out);
    assert !overflow && cleared && out[0] == 0 && out[1] == 0;
    let negative = b"((3 : Int) - (9 : Int))";
    let signed = ground_number(&negative, 0, negative.len(), b"", 32, &mut limits, &mut out);
    assert signed && out[0] == 6 && out[1] == 1;
    let division = b"((1 : Int) / (0 : Int))";
    let invalid = ground_number(&division, 0, division.len(), b"", 32, &mut limits, &mut out);
    let short = ground_number(&exact, 0, exact.len(), b"", 1, &mut limits, &mut out);
    let mut empty: [u64; 2] = [0; 2];
    let exhausted = ground_number(&exact, 0, exact.len(), b"", 32, &mut empty, &mut out);
    assert !invalid && !short && !exhausted;
    let masked = b"(Makoto.band (64 : Nat) false (42 : Int) (15 : Int))";
    let bits = mask_eval(false, &masked, 0, masked.len(), b"", 32, &mut limits, &mut out);
    assert bits == 2 && out[0] == 10 && out[1] == 0;
    let condition = b"(if (2 : Int) < (1 : Int) then (8 : Int) else (3 : Int))";
    let branch = ground_number(&condition, 0, condition.len(), b"", 32, &mut limits, &mut out);
    assert branch && out[0] == 3;
    let sequence = b"(Makoto.Seq.len (Makoto.Seq.subrange ([(3 : Int), (7 : Int)] : List Int) (0 : Int) (1 : Int)))";
    let slice = ground_number(&sequence, 0, sequence.len(), b"", 32, &mut limits, &mut out);
    assert slice && out[0] == 1;
    let reversed = b"(Makoto.Seq.len (Makoto.Seq.subrange ([(3 : Int), (7 : Int)] : List Int) (2 : Int) (1 : Int)))";
    let backwards = ground_number(&reversed, 0, reversed.len(), b"", 32, &mut limits, &mut out);
    assert !backwards;
    let variants = b"namespace MakotoPkg\ninductive m_e.T_E where\n  | v_A | v_B\nderiving DecidableEq\nend MakotoPkg\n";
    let same = b"MakotoPkg.m_e.T_E.v_A = MakotoPkg.m_e.T_E.v_A";
    let diff = b"MakotoPkg.m_e.T_E.v_A = MakotoPkg.m_e.T_E.v_B";
    let equal = ground_atom(&same, 0, same.len(), &variants, 32, &mut limits);
    let unequal = ground_atom(&diff, 0, diff.len(), &variants, 32, &mut limits);
    let unknown = ground_atom(&same, 0, same.len(), b"", 32, &mut limits);
    assert equal == 2 && unequal == 1 && unknown == 0;
    let fields = b"namespace MakotoPkg\nstructure m_e.T_V where\n  f_x : Int\n  f_y : Bool\nderiving DecidableEq\nend MakotoPkg\n";
    let record = b"({ f_x := (5 : Int), f_y := true } : MakotoPkg.m_e.T_V)";
    let agree = compare_records(&record, 0, record.len(), 0, record.len(), &fields);
    let missing = compare_records(&record, 0, record.len(), 0, record.len(), b"");
    let malformed = compare_records(&record, 0, record.len(), 0, record.len() + 1, &fields);
    assert agree == 2 && missing == 0 && malformed == 0;
    let reader = b"namespace MakotoPkg\ndef m_bytes.sf_read (xs : List Int) (offset : Int) (width : Int) : Int :=\n  @dite Int ((\xe2\x88\x80 w0 : Int, ((0 : Int) \xe2\x89\xa4 w0) \xe2\x86\x92 ((w0 < (Makoto.Seq.len xs)) \xe2\x86\x92 (((0 : Int) \xe2\x89\xa4 (Makoto.Seq.get xs w0)) \xe2\x88\xa7 ((Makoto.Seq.get xs w0) \xe2\x89\xa4 (255 : Int))))) \xe2\x88\xa7 ((((0 : Int) \xe2\x89\xa4 offset) \xe2\x88\xa7 ((0 : Int) \xe2\x89\xa4 width)) \xe2\x88\xa7 ((offset + width) \xe2\x89\xa4 (Makoto.Seq.len xs)))) (Classical.propDecidable _) (fun g0 => if c1 : width = (0 : Int) then (0 : Int) else ((Makoto.Seq.get xs offset) + ((256 : Int) * (MakotoPkg.m_bytes.sf_read xs (offset + (1 : Int)) (width - (1 : Int)))))) (fun g0 => (0 : Int))\ntermination_by (width + (1 : Int)).toNat\ndecreasing_by makoto_decreasing\nend MakotoPkg\n";
    let full = b"(MakotoPkg.m_bytes.sf_read ([(255 : Int), (255 : Int), (255 : Int), (255 : Int), (255 : Int), (255 : Int), (255 : Int), (255 : Int)] : List Int) (0 : Int) (8 : Int))";
    let word = recurrence_result(&full, 0, full.len(), &reader, &mut out);
    assert word && out[0] == 18446744073709551615 && out[1] == 0;
    let sub = b"(MakotoPkg.m_bytes.sf_read ([(6 : Int), (8 : Int), (2 : Int)] : List Int) (1 : Int) (2 : Int))";
    let little = recurrence_result(&sub, 0, sub.len(), &reader, &mut out);
    assert little && out[0] == 520 && out[1] == 0;
    let too_wide = b"(MakotoPkg.m_bytes.sf_read ([(1 : Int), (2 : Int)] : List Int) (1 : Int) (2 : Int))";
    let past = recurrence_result(&too_wide, 0, too_wide.len(), &reader, &mut out);
    let unbound = recurrence_result(&full, 0, full.len(), b"", &mut out);
    assert !past && !unbound;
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
echo 'Matched 1209 ground goals, rejected fourteen mutations and ran thirteen assertions in both modes.'

