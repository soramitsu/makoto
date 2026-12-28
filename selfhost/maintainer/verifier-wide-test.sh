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
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-wide.XXXXXXXX")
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
    for name in equal_spans term_end token_bytes u_symbol balanced letters \
        literal unsigned_digits typed_magnitude data_field data_projection \
        data_list call_term model_schema list_byte ground_list \
        declared_type option_declared case_definition transport_name \
        empty_carrier step_present rounds_end scoped_rounds_match \
        rounds_match sponge_rounds_match scoped_marked_given marked_given \
        sponge_marked_given marked_record spliced_typed childterms_record \
        sizes_enum sizes_match sizes_arm choice_decl choice_names \
        choice_unary choice_branch choice_formula linked_model linked_name \
        width_power width_fits width_model width_tag width_preserved \
        width_span width_half width_literal width_values lane_words \
        lane_table lane_vector lane_text lane_model lane_layers lane_turn \
        lane_count sponge_table sponge_map sponge_select sponge_sort \
        sponge_type sponge_state sponge_reader sponge_bound sponge_valid \
        sponge_readable sponge_xor sponge_run sponge_models sponge_types \
        sponge_options sponge_arrays sponge_initial sponge_ranges \
        sponge_prefix sponge_caller sponge_induction sponge_update \
        sponge_access sponge_checked sponge_pass sponge_written \
        sponge_leave sponge_short sponge_rejected sponge_accepted \
        sponge_final sponge_combined sponge_lookup sponge_nat sponge_length \
        sponge_output sponge_stamp sponge_absent storage_types \
        storage_extend storage_one storage_last storage_number storage_byte \
        storage_start storage_interval storage_append storage_call \
        storage_size storage_same storage_prefix region_types region_origin \
        region_next region_compact region_leave region_io_types region_get \
        region_put cursor_find cursor_decl cursor_add cursor_same \
        cursor_copy cursor_list cursor_literals cursor_origin cursor_move \
        cursor_transfer cursor_order cursor_get cursor_put cursor_claim; do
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
test "${hash%% *}" = 1384eb1fbe1fd026c042be6fb759d808ec62934f9974b238c8c9f1502baf131e
for edit in '/^fn choice_branch(/,/^}/s/ || first - local - width < 4//' \
    '/^fn width_literal(/,/^}/s/pair\[0\] > 128/pair[0] > 129/' \
    '/^fn width_values(/,/^}/s/128 - count/129 - count/' \
    '/^fn width_values(/,/^}/s/byte > 255/byte > 256/' \
    '/^fn lane_turn(/,/^}/s/word >= 9223372036854775808/word > 9223372036854775808/' \
    '/^fn sponge_table(/,/^}/s/bound > 16/bound > 17/' \
    '/^fn sponge_lookup(/,/^}/s/tags\[0\] > 16/tags[0] > 17/' \
    '/^fn cursor_move(/,/^}/s/if rows\[y + 2\] > 18446744073709551615u64 - n\[0\]/if n[0] == 0/' \
    '/^fn cursor_transfer(/,/^}/s/if start > end || end > 12/if end > 12/' \
    '/^fn cursor_get(/,/^}/s/value > 72057594037927935/value > 72057594037927936/' \
    '/^fn cursor_put(/,/^}/s/if rows\[y + 3\] > 18446744073709551615u64 - n\[0\]/if n[0] == 0/' \
    '/^fn cursor_claim(/,/^}/s/n\[0\] < 12/n[0] <= 12/'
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

fn literal_checks() uses alloc {
    let mut data: [u64; 129] = [0; 129];
    let ok = width_literal(b" ([(0 : Int), (255 : Int)] : List Int)", 1, &mut data);
    assert ok && data[0] == 2 && data[1] == 0 && data[2] == 255;
    let extra = width_literal(b"([(256 : Int)] : List Int)", 0, &mut data);
    let negative = width_literal(b"([(-1 : Int)] : List Int)", 0, &mut data);
    assert !extra && !negative;
    let last = width_literal(b"(List.replicate (128 : Nat) (17 : Int))", 0, &mut data);
    assert last && data[0] == 128 && data[128] == 17;
    let past = width_literal(b"(List.replicate (129 : Nat) (42 : Int))", 0, &mut data);
    assert !past && data[128] == 17;
    let mut n: [u64; 5] = [0; 5];
    let mut refs: [u64; 129] = [0; 129];
    refs[49] = 18446744073709551615;
    let truncated = width_values(b"", b"", &refs, &n, &data, false, false);
    assert !truncated;
}
fn rotate_checks() {
    let top = 9223372036854775808u64;
    let max = 18446744073709551615u64;
    assert lane_turn(top, 1) == 1;
    assert lane_turn(1, 63) == top;
    assert lane_turn(max, 37) == max;
    assert lane_turn(5, 64) == 5 && lane_turn(5, 0) == 5;
    assert lane_turn(9223372036854775813, 3) == 44;
}
fn text(out: &mut Vec<u8>, item: &[u8]) uses alloc {
    let ok = out_text(&mut out, &item);
    assert ok;
}
fn sponge_checks() uses alloc {
    let d = b"structure m_demo.T_Stream where\n  f_lanes : List Int\n  f_rate : Int\n  f_offset : Int\nderiving DecidableEq\n";
    let mut s: Vec<u8> = vec_new();
    text(&mut s, b"^ (x0 : MakotoPkg.m_demo.T_Stream) (x1 : MakotoPkg.m_demo.T_Stream) (x2 : MakotoPkg.m_demo.T_Stream) (x3 : Int) (x4 : List Int),\n  ");
    let first = s.len();
    text(&mut s, b"(h1 : x2 = ({ x1 with f_offset := x3 })) ;\n  ");
    text(&mut s, b"(h2 : x1 = ({ x0 with f_lanes := x4 })) ;\n  ");
    let goal = s.len();
    text(&mut s, b"x2.f_rate = x0.f_rate");
    let ok = sponge_leave(&s, &d, first, goal);
    assert ok;
    let missing = sponge_leave(&s, b"", first, goal);
    assert !missing;
    let truncated = sponge_leave(&s, &d, first, goal + 1);
    assert !truncated;
    let array = sponge_arrays(&s, &d, first, goal);
    let wrong = sponge_ranges(&s, &d, first, goal);
    assert !array && !wrong;
}
fn interval_checks() uses alloc {
    let mut s: Vec<u8> = vec_new();
    text(&mut s, b"^ (x0 : Bool) (x1 : State) (x2 : List Int) (x3 : List Int) (x4 : State) (x5 : List Int),\n  ");
    let first = s.len();
    text(&mut s, b"(h1 : (x0 = true) @ ((((x1.f_count + (2 : Int)) $ x1.f_capacity) & (x1.f_capacity $ (Makoto.Seq.len x2))) & (((1 : Int) + (2 : Int)) $ (Makoto.Seq.len x3)))) ;\n  ");
    text(&mut s, b"(h2 : x3 = ([(42 : Int), (127 : Int), (255 : Int)] : List Int)) ;\n  ");
    text(&mut s, b"(h3 : (x0 = true) ; ((x4.f_count = (x1.f_count + (2 : Int))) & (x4.f_count $ x4.f_capacity))) ;\n  ");
    text(&mut s, b"(h4 : (x0 = true) ; (^ b0_i : Int, (((0 : Int) $ b0_i) & (b0_i < (2 : Int))) ; ((Makoto.Seq.get x2 (x1.f_count + b0_i)) = (Makoto.Seq.get x3 ((1 : Int) + b0_i))))) ;\n  ");
    text(&mut s, b"(h5 : ^ b1_i : Int, (((0 : Int) $ b1_i) & (b1_i < (Makoto.Seq.len x2))) ; (((b1_i < x1.f_count) | (x4.f_count $ b1_i)) ; ((Makoto.Seq.get x2 b1_i) = (Makoto.Seq.get x5 b1_i)))) ;\n  ");
    let mut r: [u64; 129] = [0; 129];
    let mut st: [u64; 9] = [0; 9];
    st[2] = 1;
    st[3] = 3;
    st[4] = 3;
    let goal = s.len();
    let ok = storage_interval(&s, first, goal, &mut r, &mut st, true);
    assert ok && st[2] == 3 && st[7] == 127 && st[8] == 255;
    let mut second: [u64; 129] = [0; 129];
    let full = storage_interval(&s, first, goal, &mut second, &mut st, true);
    assert !full && st[2] == 3;
    let prefix = storage_prefix(&s, b"", first, goal, true, &mut st);
    assert !prefix;
}
fn cursor_checks() uses alloc {
    let mut rows: [u64; 4096] = [0; 4096];
    let mut s: Vec<u8> = vec_new();
    text(&mut s, b"^ (x0 : Int) (x1 : Int) (x2 : Bool),\n  ");
    let first = s.len();
    text(&mut s, b"x0 x1 x2 ");
    let goal = s.len();
    text(&mut s, b"(x1 = (37 : Int)) & (x2 = true)");
    let mut r: [u64; 129] = [0; 129];
    r[97] = first as u64;
    r[98] = (first + 3) as u64;
    r[99] = (first + 6) as u64;
    let types = region_types(&s, b"", first, &r, b"ab", b"c", b"", b"", b"", b"");
    let changed = region_types(&s, b"", first, &r, b"ac", b"b", b"", b"", b"", b"");
    assert types && !changed;
    let x = cursor_add(&s, b"", first, &mut rows, r[97], 1);
    assert x == 1;
    rows[x + 2] = 37;
    let y = cursor_copy(&s, b"", first, &mut rows, r[98], x);
    assert y == 17 && rows[y + 2] == 37;
    let flag = cursor_add(&s, b"", first, &mut rows, r[99], 2);
    assert flag == 33;
    rows[flag + 2] = 1;
    let ok = cursor_claim(&s, first, goal, s.len(), &rows, 2);
    let exhausted = cursor_claim(&s, first, goal, s.len(), &rows, 1);
    assert ok && !exhausted;
    rows[y + 2] = 38;
    let wrong = cursor_claim(&s, first, goal, s.len(), &rows, 2);
    assert !wrong;
    rows[0] = 4081;
    let past = cursor_find(&s, &rows, r[98], 1);
    assert past == 0;
}
fn main() uses alloc {
    literal_checks();
    rotate_checks();
    sponge_checks();
    interval_checks();
    cursor_checks();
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
echo 'Matched 1896 wide-layout goals, rejected twelve mutations and ran 25 assertions in both modes.'
