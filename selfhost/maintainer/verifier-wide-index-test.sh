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
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-wide-index.XXXXXXXX")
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
sed -n '/^pub fn out_byte(/,/^}/p; /^pub fn out_text(/,/^}/p' "$here/tools/examples.mkt" > "$pkg/src/examples.mkt"
sed '/^pub fn ex_int(/,$d' "$here/tools/examples.spec.mkt" > "$pkg/src/examples.spec.mkt"
{
    echo 'mod files;'
    echo 'mod examples;'
    echo 'use examples::out_text;'
    echo 'use examples::out_byte;'
    echo 'use files::put_decimal;'
    echo 'use files::bytes_equal;'
    echo 'use files::append_bytes;'
    for name in equal_spans append_span scope_free replace_identifier \
        substitute_name term_end token_bytes u_symbol balanced letters \
        literal binary_kind infix unsigned_digits typed_magnitude \
        data_field data_projection data_list data_number list_range \
        data_domain call_term predicate_safe predicate_value lookup_formula \
        boolean_value logical_value closed_truth model_schema \
        recurrence_kind recurrence_result group_schema verdict enum_same \
        list_byte ground_list compare_spans ground_term ground_read \
        ground_atom closed_arm record_tag compare_records declared_type \
        option_declared case_definition transport_name fold_word \
        fold_pattern fold_bytes step_present rounds_end scoped_rounds_match \
        rounds_match scoped_marked_given marked_given spelling_bytes \
        spliced_typed sizes_enum linked_model linked_name vector_binder \
        width_power width_fits width_model width_tag width_preserved \
        width_fields width_span width_half width_admits width_literal \
        width_values width_samples width_examples width_size width_status \
        width_written width_bytes width_produced sponge_nat; do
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
test "${hash%% *}" = b4c954a5ec110d4173a1d76e38fd8b132a8ff9c9b1ed7cda0d78f9c5dfcdb9bf
for edit in '/^fn closed_truth(/,/^}/s/decreases hi\[0\]/decreases hi[2]/' \
    '/^fn fold_bytes(/,/^}/s/decreases hi\[0\]/decreases hi[2]/' \
    '/^fn spelling_bytes(/,/^}/s/decreases data\[0\]/decreases data[2]/' \
    '/^fn width_examples(/,/^}/s/decreases data\[0\]/decreases data[129]/' \
    '/^fn width_produced(/,/^}/s/decreases data\[0\]/decreases data[129]/'
do
    sed "$edit" "$work/source" > "$work/fault"
    if cmp -s "$work/source" "$work/fault"; then echo "Mutation absent $edit" >&2; exit 1; fi
    rc=0
    "$bin/makoto-derive" inventory-full "$work/fault" > "$work/bad" 2> "$work/err" || rc=$?
    test "$rc" = 1
    test ! -s "$work/bad"
    grep -q '^Cannot establish main::.*\.spec_wf\.1' "$work/err"
done
sed '/^fn main() {}/,$d' "$work/source" > "$work/run"
cat >> "$work/run" <<'MKT'

fn bounded(form: &[u8], budget: u64) -> u8 uses alloc {
    let mut raw: Vec<u8> = vec_new();
    let wrote = out_text(&mut raw, &form);
    if !wrote { return 0; }
    let mut steps: [u64; 2] = [0; 2];
    steps[0] = budget;
    steps[1] = 32768;
    return closed_truth(&raw, b"", 0, raw.len(), 32, 1, 1, &mut steps);
}
fn main() uses alloc {
    let universal = bounded(b"^ x : Int, (((0 : Int) $ x) & (x < (3 : Int))) ; True", 4);
    let exhausted = bounded(b"^ x : Int, (((0 : Int) $ x) & (x < (3 : Int))) ; True", 3);
    let missed = bounded(b"^ x : Int, (((0 : Int) $ x) & (x < (3 : Int))) ; False", 4);
    let empty = bounded(b"^ x : Int, (((3 : Int) $ x) & (x < (3 : Int))) ; False", 1);
    assert universal == 2 && exhausted == 0;
    assert missed == 1 && empty == 2;
    let bytes = b" ([(1 : Int), (2 : Int), (255 : Int)] : List Int)";
    let mut out: Vec<u8> = vec_new();
    let ok = spelling_bytes(&bytes, 1, bytes.len(), &mut out);
    assert ok && out.len() == 3 && out[0] == 1 && out[1] == 2 && out[2] == 255;
    let edge = b" (List.replicate (64 : Nat) (5 : Int))";
    let past = b" (List.replicate (65 : Nat) (6 : Int))";
    let full = spelling_bytes(&edge, 1, edge.len(), &mut out);
    let over = spelling_bytes(&past, 1, past.len(), &mut out);
    assert full && !over && out.len() == 67 && out[66] == 5;
    let mut steps: [u64; 2] = [0; 2];
    let mut pair: [u64; 2] = [0; 2];
    let invalid = fold_bytes(&bytes, 1, bytes.len(), b"", &mut steps, &mut pair);
    assert !invalid;
    let mut refs: [u64; 129] = [0; 129];
    let produced = width_produced(&bytes, b"", 0, 1, &mut refs, 1);
    let absent = width_examples(b"match (some ", b"");
    assert !produced && !absent;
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
echo 'Matched 2057 goals including ten indexed-measure checks, rejected five mutations and ran six assertions in both modes.'
