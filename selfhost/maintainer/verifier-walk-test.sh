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
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-walk.XXXXXXXX")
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
    for name in equal_spans append_span term_end token_bytes u_symbol balanced \
        letters literal binary_kind unsigned_digits typed_magnitude \
        data_field data_projection data_list call_term checked_arms \
        record_tag declared_type option_declared case_definition \
        transport_name empty_carrier empty_arm power_match ground_space \
        ground_copy ground_finish ground_scalar ground_prop ground_sorted \
        ground_lookup ground_bind ground_definition ground_key ground_cached \
        ground_save ground_argument ground_separator ground_field \
        ground_binary ground_pow ground_structure ground_measure ground_walk \
        ground_comparison wide_add wide_product wide_operation wide_tag \
        output_length ranged_repeat ranged_read carry_given selected_absent \
        checked_measure; do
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
test "${hash%% *}" = 3109f355b148b62d95c224dd9867b30b646bdc5a94c2834b55a1b151369ea8d7
for edit in '/if a\[8\] == 0 {/d' \
    '/if item_at >= 49152/d' \
    '/if here - prior < 2 || prior_size/d' \
    '/if a\[7\] >= 256 {/d' \
    '/if r - l <= 3 { return false; }/d' \
    '/if left >= s.len() || s.len() - left <= 17/d' \
    '/if name >= s.len() { return false; }/d' \
    '/if prefix >= r || width >= r - prefix/d' \
    '/if value > 65533 { return false; }/d' \
    '/if r - l <= 9 { return false; }/d' \
    '/if width > 18446744073709551615 - member/d'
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
    let mut a: [u64; 65535] = [0; 65535];
    a[0] = 1024;
    a[1] = 4096;
    a[5] = 16;
    a[6] = 49152;
    let product = b"((6 : Int) * (7 : Int))";
    let ok = ground_walk(&product, 0, 80, 0, product.len(), 0, 0, 0, 0, 0, &mut a);
    assert ok && a[0] == 1027 && a[1025] == 1 && a[1026] == 42;
    a[0] = 1024;
    let bad = b"((1 : Int) / (0 : Int))";
    let zero = ground_walk(&bad, 0, 80, 0, bad.len(), 0, 0, 0, 0, 0, &mut a);
    assert !zero;
    a[0] = 1024;
    let same = b"((6 : Int) = (6 : Int))";
    let yes = ground_walk(&same, 0, 80, 0, same.len(), 0, 0, 0, 0, 0, &mut a);
    assert yes && a[1025] == 5 && a[1026] == 1;
    a[0] = 1024;
    let different = b"((6 : Int) = (7 : Int))";
    let no = ground_walk(&different, 0, 80, 0, different.len(), 0, 0, 0, 0, 0, &mut a);
    assert no && a[1025] == 5 && a[1026] == 0;
    a[0] = 1024;
    let list = b"([(3 : Int), (5 : Int)] : List Int)";
    let made = ground_walk(&list, 0, 80, 0, list.len(), 0, 0, 0, 0, 0, &mut a);
    assert made && a[0] == 1028 && a[1024] == 4 && a[1025] == 2 && a[1026] == 3 && a[1027] == 5;
    a[0] = 1024;
    let get = b"Makoto.Seq.get ([(3 : Int), (5 : Int)] : List Int) (1 : Int)";
    let read = ground_walk(&get, 0, 80, 0, get.len(), 0, 0, 0, 0, 0, &mut a);
    assert read && a[1025] == 1 && a[1026] == 5;
    a[0] = 1024;
    let beyond = b"Makoto.Seq.get ([(3 : Int), (5 : Int)] : List Int) (2 : Int)";
    let invalid = ground_walk(&beyond, 0, 80, 0, beyond.len(), 0, 0, 0, 0, 0, &mut a);
    assert !invalid;
    a[0] = 1024;
    a[9] = 1;
    let conditional = b"if (6 : Int) = (7 : Int) then (1 : Int) else (2 : Int)";
    let branch = ground_walk(&conditional, 0, 80, 0, conditional.len(), 0, 0, 0, 0, 0, &mut a);
    assert branch && a[1025] == 1 && a[1026] == 2;
    a[0] = 1024;
    let guarded = b"if c3 : (6 : Int) = (6 : Int) then (3 : Int) else (4 : Int)";
    let selected = ground_walk(&guarded, 0, 80, 0, guarded.len(), 0, 0, 0, 0, 0, &mut a);
    assert selected && a[1026] == 3;
    a[0] = 1024;
    let shallow = ground_walk(&product, 0, 4, 0, product.len(), 0, 0, 0, 0, 0, &mut a);
    let outside = ground_walk(&product, 0, 80, 0, product.len() + 1, 0, 0, 0, 0, 0, &mut a);
    assert !shallow && !outside;
    a[0] = 49151;
    let full = ground_walk(&list, 0, 80, 0, list.len(), 0, 0, 0, 0, 0, &mut a);
    assert !full;
    a[0] = 1024;
    a[1] = 0;
    let exhausted = ground_walk(&same, 0, 80, 0, same.len(), 0, 0, 0, 0, 0, &mut a);
    assert !exhausted;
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
echo 'Matched 2,493 evaluator goals, rejected eleven mutations and ran twelve assertions in both modes.'

