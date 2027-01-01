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
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-records.XXXXXXXX")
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
    for name in equal_spans token_bytes balanced letters literal unsigned_digits \
        typed_magnitude call_term record_kind record_ints enum_bounds \
        else_literal domain_table if_value; do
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
test "${hash%% *}" = fb80ff6ed1af20590c2733d292eca018b88f6b830921b93c430b39512f8ae9f9
for edit in '/if width >= defs.len() - name/d' \
    '/if p <= line/d' \
    '/if start <= line/d' \
    '/if width >= b - prefix/d' \
    '/if field >= b || last - declaration/d' \
    '/if width >= defs.len() - type_at/d' \
    '/if end - x >= defs.len() - subject/d' \
    '/invariant right <= last/d' \
    's/name >= b || b - name <= 1/name + 1 >= b/' \
    's/sep >= b || b - sep <= 6/sep + 6 >= b/' \
    's/ || hi > s.len()//' \
    's/ || b > s.len()//' \
    's/stop > b || b - stop != 3/stop + 3 != b/' \
    's/digit > 5 {/digit > 6 {/'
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
    let changes = b"\xe2\x88\x80 (x : MakotoPkg.m_rec.T_R) (y : MakotoPkg.m_rec.T_R) x = ({ y with f_a := (9 : Int) })";
    let structure = b"structure m_rec.T_R where\n  f_a : Int\n  f_b : Int\n";
    let mut facts: Vec<u8> = vec_new();
    let update = record_ints(&changes, 56, changes.len(), 56, &structure, &mut facts);
    let exact = bytes_equal(&facts, b"(h0 : x.f_a = (9 : Int)) \xe2\x86\x92\n  (h0 : x.f_b = y.f_b) \xe2\x86\x92\n  ");
    assert update && exact;
    let mut untouched: Vec<u8> = vec_new();
    let absent = record_ints(&changes, 56, changes.len(), 56, b"structure m_rec.T_R where\n  f_b : Int\n", &mut untouched);
    assert absent && untouched.len() == 0;
    let mut span: [u64; 2] = [0; 2];
    let invalid = record_kind(&changes, 56, 3, changes.len() + 1, &mut span);
    let reversed = record_kind(&changes, 56, 3, 2, &mut span);
    assert !invalid && !reversed;
    let arms = b"\xe2\x88\x80 (x : MakotoPkg.m_e.T_E) t = (match x with | MakotoPkg.m_e.T_E.v_A => (9 : Int) | MakotoPkg.m_e.T_E.v_B => (2 : Int))";
    let cases = b"inductive m_e.T_E where\n  | v_A | v_B\nderiving DecidableEq\n";
    let mut bounds: Vec<u8> = vec_new();
    let got = enum_bounds(&arms, 28, arms.len(), 28, &cases, &mut bounds);
    let tight = bytes_equal(&bounds, b"(h0 : ((2 : Int) \xe2\x89\xa4 t) \xe2\x88\xa7 (t \xe2\x89\xa4 (9 : Int))) \xe2\x86\x92\n  ");
    assert got && tight;
    let mut mismatch: Vec<u8> = vec_new();
    let moved = enum_bounds(&arms, 28, arms.len(), 28, b"inductive m_e.T_E where\n  | v_B | v_A\n", &mut mismatch);
    let extra = enum_bounds(&arms, 28, arms.len(), 28, b"inductive m_e.T_E where\n  | v_A | v_B | v_C\n", &mut mismatch);
    assert moved && extra && mismatch.len() == 0;
    let text = b"\xe2\x88\x80 (x : MakotoPkg.m_e.T_E) (MakotoPkg.m_e.sf_code x)";
    let defs = b"inductive m_e.T_E where\n  | v_A | v_B\nderiving DecidableEq\ndef m_e.sf_code (x : MakotoPkg.m_e.T_E) : Int :=\n  match x with | MakotoPkg.m_e.T_E.v_A => (9 : Int) | MakotoPkg.m_e.T_E.v_B => (2 : Int)\n";
    let mut table: Vec<u8> = vec_new();
    let ok = domain_table(&text, 28, text.len(), 28, &defs, &mut table);
    let original = bytes_equal(&table, &arms);
    assert ok && original;
    let mut none: Vec<u8> = vec_new();
    let unknown = domain_table(&text, 28, text.len(), 28, &cases, &mut none);
    assert !unknown && none.len() == 0;
    let conditional = b"(if flag = true then (1 : Int) else (8 : Int))";
    let mut rhs: Vec<u8> = vec_new();
    let branch = if_value(&conditional, 0, conditional.len(), 1, &mut rhs);
    let eight = bytes_equal(&rhs, b"(8 : Int)");
    assert branch && eight;
    let out_of_range = if_value(&conditional, 0, conditional.len(), 2, &mut none);
    assert !out_of_range && none.len() == 0;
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
echo 'Matched 368 record and enum goals, rejected fourteen mutations and ran nine assertions in both modes.'

