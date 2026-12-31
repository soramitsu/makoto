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
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-list-contexts.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
pkg=${3:-$work/pkg}
mkdir "$pkg"
mkdir "$pkg/src"
cp "$here/Kamotsu.toml" "$here/Kotowari.toml" "$pkg/"
sed '/^\/\/ Only ENOENT/,$d' "$here/tools/files.mkt" > "$pkg/src/files.mkt"
sed '/^pub fn argument_absent/,$d' "$here/tools/files.spec.mkt" > "$pkg/src/files.spec.mkt"
sed -n '/^pub fn put_decimal(/,/^}/p' "$here/tools/files.mkt" >> "$pkg/src/files.mkt"
sed -n '/^pub fn put_decimal(/,/^example put_decimal.*forbids true;/p' "$here/tools/files.spec.mkt" >> "$pkg/src/files.spec.mkt"
sed -n '/^pub fn out_byte(/,/^}/p; /^pub fn out_text(/,/^}/p' "$here/tools/examples.mkt" > "$pkg/src/examples.mkt"
sed '/^pub fn ex_int(/,$d' "$here/tools/examples.spec.mkt" > "$pkg/src/examples.spec.mkt"
{
    echo 'mod files;'
    echo 'mod examples;'
    echo 'use examples::out_text;'
    echo 'use examples::out_byte;'
    echo 'use files::bytes_equal;'
    echo 'use files::append_bytes;'
    echo 'use files::put_decimal;'
    for name in equal_spans append_span stop_record word_ranges scope_free \
        unique_symbol replace_identifier substitute_name instantiate \
        first_index specialize term_end is_list updated_list mark_symbols \
        symbol_digit reduced_context token_bytes u_symbol balanced letters \
        literal intern boolean binary_kind infix project_term \
        abstract_formula scalar_projection unsigned_digits typed_magnitude \
        call_term split_statement in_header aliases alias_span option_arms \
        record_kind model_schema group_schema context_rows context_find \
        declared_type option_declared case_definition transport_name \
        region_shape region_part region_base fixed_limit region_case \
        power_match power_schema stripe_form stripe_schema carry_given \
        step_present step_plain slots_update slots_prior slots_bound \
        writes_schema writes_contract writes_guard extended_fact \
        extended_bytes finished_pair finished_header word_aliases seven_row \
        seven_digits routed_none routed_previous routed_fill routed_alias \
        routed_interval routed_prior routed_frame routed_shift walking_params \
        walking_next walking_recursive walking_prior walking_get \
        tails_interval tails_byte leading_consequence leading_short \
        leading_pair leading_bounds leading_hypothesis leading_read \
        leading_join bulk_expand bulk_padded bulk_equiv bulk_tail bulk_back \
        utf_anchor utf_asciis utf_two utf_apply utf_update utf_structure \
        utf_copy room_width room_width_row room_invalid room_span room_record \
        room_neq room_reserved wrapped_contains offsets_row offsets_mask \
        offsets_range packet_fixed packet_compact octets_written octets_read \
        opened_form opened_clause opened_payload opened_header opened_padding \
        opened_pad_end opened_bad_index opened_structure opened_success \
        opened_failure inspected_index inspected_disagree inspected_alias \
        inspected_add inspected_read; do
        case "$name" in
            scalar_projection|region_case)
                # These two dependencies declare their allocation effects
                # in the public specification. Keep them in this module.
                sed -n "/^pub fn $name(/p" "$here/tools/abstracted.spec.mkt" \
                    | sed 's/^pub //;s/;$/ {/'
                sed -n "/^pub fn $name(/,/^}/p" "$here/tools/abstracted.mkt" | sed '1d'
                ;;
            *)
                sed -n "/^fn $name(/,/^}/p" "$here/tools/abstracted.mkt"
                ;;
        esac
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
test "${hash%% *}" = faff5b234010c4a187679888087a2e7044714f70db0858f3c182445f1f87c46b
for mutation in 'word_aliases:/invariant l <= p .*. start <= p$/d' \
    'utf_anchor:/^fn utf_anchor(/,/^}/s/if name >= r || r - name <= 11/if name >= r/' \
    'offsets_range:/^fn offsets_range(/,/^}/s/if goal >= s.len()/if goal == 0/' \
    'inspected_index:/^fn inspected_index(/,/^}/s/if width < r - base/if width > 0/'
do
    item=${mutation%%:*}
    edit=${mutation#*:}
    sed "$edit" "$work/source" > "$work/fault"
    if cmp -s "$work/source" "$work/fault"; then echo "Mutation absent $edit" >&2; exit 1; fi
    rc=0
    "$bin/makoto-derive" replay-stream "$work/fault" > "$work/bad" 2> "$work/err" || rc=$?
    test "$rc" = 1
    test ! -s "$work/bad"
    grep -q "^Cannot establish main::${item}#" "$work/err"
done
sed '/^fn main() {}/,$d' "$work/source" > "$work/run"
cat >> "$work/run" <<'MKT'
fn test_offsets() uses alloc {
    let mut stmt: Vec<u8> = vec_new();
    let first = out_text(&mut stmt, b"^ (x1 : Int) (x2 : Bool) (x3 : Int),\n  ");
    let goal = stmt.len();
    let body = out_text(&mut stmt, b"(x1 = (0 : Int)) | (x1 # (40 : Int))");
    assert first && body;
    let mut args: [u64; 12] = [0; 12];
    args[0] = 5;
    args[1] = 7;
    args[2] = 16;
    args[3] = 18;
    args[4] = 28;
    args[5] = 30;
    let mut text: Vec<u8> = vec_new();
    let good = offsets_range(&stmt, goal, &args, &mut text);
    assert good && text.len() > 0;
    let mut bad: Vec<u8> = vec_new();
    let truncated = offsets_range(&stmt, goal + 1, &args, &mut bad);
    let outside = offsets_range(&stmt, 18446744073709551615, &args, &mut bad);
    assert !truncated && !outside && bad.len() == 0;
    let mut claim: Vec<u8> = vec_new();
    let formed = inspected_add(&stmt, goal, b"x1 = x1", &mut claim);
    assert formed && claim.len() > 1 && claim[claim.len() - 1] == 0;
    let missing = inspected_add(&stmt, stmt.len() + 1, b"x1 = x1", &mut bad);
    assert !missing && bad.len() == 0;
}
fn test_reads() uses alloc {
    let mut stmt: Vec<u8> = vec_new();
    let typed = out_text(&mut stmt, b"^ (x1 : List Int) (x2 : Int) (x3 : Int) (x4 : Int) (x5 : Bool),\n  ");
    let first = stmt.len();
    let facts = out_text(&mut stmt, b"(h0 : x2 = x4) ;\n  (h1 : x3 = (Makoto.Seq.get x1 x2)) ;\n  ");
    let goal = stmt.len();
    let ending = append_bytes(&mut stmt, b"true");
    assert typed && facts && ending;
    let mut guards: Vec<u8> = vec_new();
    let found = inspected_read(&stmt, first, goal, b"x1", b"x4", &mut guards);
    let other = inspected_read(&stmt, first, goal, b"x1", b"x5", &mut guards);
    let label = token_bytes(&stmt, found, b"x3 = ");
    assert found > first && label && other == 0 && guards.len() == 0;
    let mut rows: [u64; 2049] = [0; 2049];
    let captured = context_rows(&stmt, first, goal, &mut rows);
    let position = inspected_index(&stmt, first, &rows, b"x1");
    let named = token_bytes(&stmt, position, b"x2)");
    assert captured && named && position > first;
    let mut second: Vec<u8> = vec_new();
    let header = append_bytes(&mut second, &stmt[0..first]);
    let conditional = out_text(&mut second, b"(h0 : (x5 = true) ; (x2 = x4)) ;\n  (h1 : (x5 = true) ; (x3 = (Makoto.Seq.get x1 x2))) ;\n  ");
    let next = second.len();
    let placed = append_bytes(&mut second, b"true");
    assert header && conditional && placed;
    let read = inspected_read(&second, first, next, b"x1", b"x4", &mut guards);
    let guard = bytes_equal(&guards, b"(x5 = true)");
    assert read > first && guard;
}
fn test_padding() uses alloc {
    let mut stmt: Vec<u8> = vec_new();
    let typed = out_text(&mut stmt, b"^ (x1 : List Int) (x2 : Int),\n  ");
    let first = stmt.len();
    let fact = out_text(&mut stmt, b"(h0 : pad x1 x2) ;\n  ");
    let goal = stmt.len();
    let ending = append_bytes(&mut stmt, b"true");
    assert typed && fact && ending;
    let mut names: [u64; 12] = [0; 12];
    names[9] = 3;
    let mut args: [u64; 12] = [0; 12];
    args[0] = 5;
    args[1] = 7;
    let value = opened_pad_end(&stmt, first, goal, &args, b"pad", &names);
    let absent = opened_pad_end(&stmt, first, goal, &args, b"bad", &names);
    let same = token_bytes(&stmt, value, b"x2)");
    assert value != 0 && same && absent == 0;
}
fn main() uses alloc {
    test_offsets();
    test_reads();
    test_padding();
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
echo 'Matched 3389 list context goals, rejected four mutations and ran 12 assertions in both modes.'
