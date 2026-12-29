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
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-scan-paths.XXXXXXXX")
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
    echo 'use files::bytes_equal;'
    echo 'use files::append_bytes;'
    echo 'use files::put_decimal;'
    for name in equal_spans append_span scope_free replace_identifier \
        substitute_name term_end token_bytes u_symbol balanced letters \
        literal unsigned_digits typed_magnitude data_field data_projection \
        data_list call_term predicate_safe predicate_value alias_span \
        record_kind model_schema list_byte ground_list ground_term \
        context_rows context_find context_value declared_type option_declared \
        case_piece case_definition transport_name stored_bound stored_number \
        stored_read stored_call region_shape bridge_number power_match \
        power_schema ground_space wide_tag width_schema stripe_form \
        stripe_schema carry_given step_present step_plain slots_update \
        slots_prior slots_bound returned_payload packed_schema packed_args \
        packed_aligned writes_schema writes_contract writes_guard \
        extended_fact extended_bytes finished_pair finished_header \
        finished_prior finished_values finished_count finished_some \
        finished_none word_set word_schema word_test word_division word_left \
        lookup_alias lookup_reads lookup_payload matched_number \
        matched_argument seven_row seven_operand seven_store seven_digits \
        seven_limit seven_goal seven_assemble seven_progress inlined_symbol \
        inlined_body inlined_replace inlined_reduce choices_terms \
        choices_flag choices_facts headers_prefix headers_literal headers_one \
        walking_params walking_next walking_schema walking_recursive \
        walking_count walking_goal walking_get walking_scan tails_interval \
        tails_prior tails_table tails_equation bulk_expand bulk_scan \
        bulk_word_form bulk_word bulk_equiv bulk_prior bulk_predicate \
        bulk_tail bulk_negation flags_body flags_decision flags_test \
        flags_path flags_arm utf_structure room_width_row wrapped_contains \
        wrapped_width wrapped_allowed wrapped_join wrapped_observation \
        wrapped_some wrapped_none packet_model joint_rewrite joint_fact \
        joint_leaf octets_model visible_lists visible_metadata visible_magic \
        visible_bounded visible_layout visible_prior opened_form opened_model \
        opened_start opened_bad_index opened_structure inspected_index; do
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
test "${hash%% *}" = 32266dc0a8555408a4c87c8093824f729c32e895f7093df5b6aec815d9097053
for mutation in 'finished_header:/^fn finished_header(/,/^}/s/if l >= r || r > s.len()/if r > s.len()/' \
    'inlined_replace:/invariant start <= p .* p <= t.len()/d' \
    'bulk_equiv:/^fn bulk_equiv(/,/^}/s/if list >= r - prefix/if list == 0/' \
    'flags_arm:/if offset > 18446744073709551615 - delta/d'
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
fn extra() uses alloc {
    let mut rows: [u64; 2049] = [0; 2049];
    let mut args: [u64; 12] = [0; 12];
    let mut read: [u64; 4] = [0; 4];
    let max = 18446744073709551615u64;
    let n = max as usize;
    rows[0] = max;
    rows[3] = max;
    rows[4] = max;
    let get = walking_get(b"", 0, &rows, b"", 1, &mut read);
    let index = inspected_index(b"", 0, &rows, b"x1");
    let bad = opened_bad_index(b"", 0, &rows, &args);
    let matched = room_width_row(b"", 0, &rows, b"x1", b"x2", &mut read);
    assert get == 0 && index == 0 && bad == 0 && !matched;
    let header = finished_header(b"", 0, n, n, &mut args);
    let tail = tails_interval(b"", 0, n, n, &mut args);
    let equiv = bulk_equiv(b"", 0, n, n, &mut args);
    assert !header && !tail && !equiv;
    let mut names: [u64; 12] = [0; 12];
    names[1] = max;
    let mut dst: Vec<u8> = vec_new();
    let short = opened_form(b"%1", b"", b"", &args, b"bad", &names, &mut dst);
    assert !short;
}
fn source(term: &[u8]) -> Vec<u8> uses alloc {
    let mut s: Vec<u8> = vec_new();
    let added = append_bytes(&mut s, b"abc (x1 : List Int) (x2 : Int) (x3 : Int) (x4 : Int) (x5 : Int)\n");
    let rendered = out_text(&mut s, &term);
    assert added && rendered;
    return s;
}
fn spans(args: &mut [u64; 12]) {
    args[0] = 5;
    args[1] = 7;
    args[2] = 21;
    args[3] = 23;
    args[4] = 32;
    args[5] = 34;
    args[6] = 43;
    args[7] = 45;
    args[8] = 54;
    args[9] = 56;
    args[10] = 54;
    args[11] = 56;
}
fn row(rows: &mut [u64; 2049], end: usize) {
    rows[0] = 5;
    rows[1] = 54;
    rows[2] = 56;
    rows[3] = 64;
    rows[4] = end as u64;
}
fn test_forms() uses alloc {
    let mut args: [u64; 12] = [0; 12];
    let header = source(b"(MakotoPkg.m_demo.sf_head x1 x2 (Makoto.Seq.len x1) (MakotoPkg.m_demo.sf_stride x3))");
    let valid = finished_header(&header, 64, 64, header.len(), &mut args);
    let missing = finished_header(&header, 64, 64, header.len() - 1, &mut args);
    assert valid && !missing;
    let bulk = source(b"(MakotoPkg.m_demo.sf_bulk x1 x2 x3 (0 : Int)) @ (MakotoPkg.m_demo.sf_bulk x1 x4 x3 x5)");
    let good = bulk_equiv(&bulk, 64, 64, bulk.len(), &mut args);
    assert good;
    let short = bulk_equiv(&bulk, 64, 64, bulk.len() - 1, &mut args);
    assert !short;
    let tails = source(b"(MakotoPkg.m_demo.sf_scan x1 x2 x3) @ ((^ b7 : Int, ((x4 $ b7) & (b7 < x5)) ; (((128 : Int) $ (Makoto.Seq.get x1 b7)) & ((Makoto.Seq.get x1 b7) $ (191 : Int)))) & (MakotoPkg.m_demo.sf_scan x1 x5 x3))");
    let found = tails_interval(&tails, 64, 64, tails.len(), &mut args);
    assert found;
    let truncated = tails_interval(&tails, 64, 64, tails.len() - 1, &mut args);
    assert !truncated;
    let next = walking_next(&bulk, 64);
    assert next == 65;
    let mut names: [u64; 12] = [0; 12];
    names[0] = 0;
    names[1] = 4;
    names[10] = 4;
    names[11] = 7;
    let mut raw: Vec<u8> = vec_new();
    let wrote = opened_form(b"(%1 !1 !0 %6 !6)", b"item", &tails, &args, b"foozbar", &names, &mut raw);
    let same = bytes_equal(&raw, b"(fooz x1 item bar x5)");
    assert wrote && same;
}
fn test_rows() uses alloc {
    let mut rows: [u64; 2049] = [0; 2049];
    let mut args: [u64; 12] = [0; 12];
    spans(&mut args);
    let tail = source(b"(foo x1 (x4 + x2) x3)");
    row(&mut rows, tail.len());
    let prior = bulk_tail(&tail, 64, &rows, b"foo", &args);
    assert prior == 78;
    let wrong = bulk_tail(&tail, 64, &rows, b"whatever", &args);
    assert wrong == 0;
    let item = source(b"(Makoto.Seq.get x1 x2)");
    row(&mut rows, item.len());
    let mut read: [u64; 4] = [0; 4];
    let get = walking_get(&item, 64, &rows, b"x1", 1, &mut read);
    let other = walking_get(&item, 64, &rows, b"x2", 1, &mut read);
    assert get == 1 && other == 0 && read[2] == 83;
    let index = inspected_index(&item, 64, &rows, b"x1");
    let bad = opened_bad_index(&item, 64, &rows, &args);
    assert index == 83 && bad == index;
    rows[4] = (item.len() - 1) as u64;
    let missing = inspected_index(&item, 64, &rows, b"x1");
    let wrong_end = opened_bad_index(&item, 64, &rows, &args);
    assert missing == 0 && wrong_end == 0;
    let choice = source(b"(if enabled = true then (count x2) else (8 : Int))");
    row(&mut rows, choice.len());
    let matched = room_width_row(&choice, 64, &rows, b"enabled", b"count", &mut read);
    let no = room_width_row(&choice, 64, &rows, b"disabled", b"count", &mut read);
    assert matched && !no;
}
fn test_expansion() uses alloc {
    let mut rows: [u64; 2049] = [0; 2049];
    let mut params: [u64; 8] = [0; 8];
    let mut budget: [u64; 2] = [0; 2];
    let item = source(b"(x5 + x3) x2");
    row(&mut rows, item.len());
    rows[3] = 74;
    params[0] = 21;
    params[1] = 23;
    params[6] = 32;
    params[7] = 34;
    budget[0] = 2;
    let mut raw: Vec<u8> = vec_new();
    let expanded = bulk_expand(&item, 64, &rows, 64, 73, &params, 2, &mut budget, &mut raw);
    let same = bytes_equal(&raw, b"(x2 + x3)");
    assert expanded && same && budget[0] == 0;
    let empty = bulk_expand(&item, 64, &rows, 64, 73, &params, 2, &mut budget, &mut raw);
    assert !empty;
}
fn test_types() uses alloc {
    let ty = utf_structure(b"\nnoise\nstructure Item where\n  data : List Int\n  count : Int\nderiving DecidableEq\nlast", b"Item", b"data", b"count");
    let dup = utf_structure(b"structure Item where\n  data : List Int\n  count : Int\nderiving DecidableEq\nstructure Item where\n", b"Item", b"data", b"count");
    assert ty && !dup;
    let layout = opened_structure(b"\nstructure m_demo.T_Item where\n  f_start : Int\n  f_layout : MakotoPkg.m_demo.T_Mode\nderiving DecidableEq\n", b"MakotoPkg.m_demo.T_Item", b"MakotoPkg.m_demo.T_Mode");
    assert layout;
}
fn test_lookup() uses alloc {
    let mut stmt: Vec<u8> = vec_new();
    let typed = out_text(&mut stmt, b"^ (x1 : List Int) (x2 : Int) (x3 : Int) (x4 : Int) (x5 : Bool),\n  ");
    let first = stmt.len();
    let facts = out_text(&mut stmt, b"(h0 : x2 = x4) ;\n  (h1 : x3 = (Makoto.Seq.get x1 x2)) ;\n  (h2 : (x5 = true) ; (x3 = (Makoto.Seq.get x1 x2))) ;\n  ");
    let goal = stmt.len();
    let ending = append_bytes(&mut stmt, b"true");
    assert typed && facts && ending;
    let mut wanted: Vec<u8> = vec_new();
    let built = out_text(&mut wanted, b"(h0 : x3 = (Makoto.Seq.get x1 x4)) ;\n  (h0 : (x5 = true) ; (x3 = (Makoto.Seq.get x1 x4))) ;\n  ");
    let mut actual: Vec<u8> = vec_new();
    let ok = lookup_reads(&stmt, first, goal, &mut actual);
    let same = bytes_equal(&actual, &wanted);
    assert built && ok && same;
    let mut bad: Vec<u8> = vec_new();
    let outside = lookup_reads(&stmt, first, stmt.len() + 1, &mut bad);
    assert !outside && bad.len() == 0;
}
fn main() uses alloc {
    test_lookup();
    test_forms();
    test_rows();
    test_expansion();
    test_types();
    extra();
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
echo 'Matched 3640 scan path goals, rejected four mutations and ran 24 assertions in both modes.'
