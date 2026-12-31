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
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-tuples.XXXXXXXX")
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
    echo 'use examples::out_byte;'
    for name in starts word group scalar fresh tuple_types tuple_type \
        tuple_lookup tuple_binders tuple_argument component tuple_term \
        tuple_reduce argument_end tuple_predicate tuple_parameter \
        tuple_operand tuple_calls tuple_projection order_fact difference_text \
        permute_difference translate_difference difference_open; do
        sed -n "/^fn $name(/,/^}/p" "$here/tools/optional.mkt"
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
test "${hash%% *}" = df1a331ee2d20cf59b73deae5a289241cad6ee3934153a24a027ed0c28e19f58
for edit in 's/if at_type > 268/if at_type > 510/' \
    's/slot >= at_type + 35/slot >= at_type + 512/' \
    's/if i > 268/if i > 269/' \
    's/ || b > defs.len()//' \
    's/ctx.len() < 2 ||/ctx.len() < 1 ||/' \
    's/if limit - i < 2/if limit - i < 1/' \
    's/if i >= 511/if i > 511/' \
    '/if kind > 268/d' \
    's/field - ty >= 34/field - ty > 34/' \
    's/if offset >= arg.len()/if offset > arg.len()/' \
    's/if field <= arg/if field < arg/' \
    '/invariant depth <= field/d' \
    's/n >= 16/n > 16/' \
    '/if hyps == 18446744073709551615/d' \
    's/ || right_end > s.len()//'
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
    let defs = b"structure m_rec.T_R where\n  f_a : Int\n  f_b : Bool\nderiving DecidableEq\n";
    let field = b"\xe2\x88\x80 (r : MakotoPkg.m_rec.T_R),\n  (r.f_a = (1 : Int))";
    let mut out: Vec<u8> = vec_new();
    let bound = tuple_projection(&field, &defs, false, false, false, &mut out);
    let correct = bytes_equal(&out, b"\xe2\x88\x80 (w320_5 : Int) (w320_7 : Bool),\n  (w320_5 = (1 : Int))");
    assert bound && correct;
    let record = b"(({ f_a := (4 : Int), f_b := true } : MakotoPkg.m_rec.T_R).f_b)";
    let mut value: Vec<u8> = vec_new();
    let selected = tuple_projection(&record, &defs, false, false, false, &mut value);
    let expected = bytes_equal(&value, b"true");
    assert selected && expected;
    let mut bad: Vec<u8> = vec_new();
    let unknown = tuple_projection(b"\xe2\x88\x80 (r : MakotoPkg.m_rec.T_R),\n  r.f_x", &defs, false, false, false, &mut bad);
    let swapped = tuple_projection(b"(({ f_b := true, f_a := (4 : Int) } : MakotoPkg.m_rec.T_R).f_b)", &defs, false, false, false, &mut bad);
    let collision = tuple_projection(b"\xe2\x88\x80 (w320_5 : Int),\n  true", &defs, false, false, false, &mut bad);
    assert !unknown && !swapped && !collision;
    let update = b"\xe2\x88\x80 (r : MakotoPkg.m_rec.T_R) (x : Int),\n  ({ r with f_a := x }).f_a = x";
    let mut replaced: Vec<u8> = vec_new();
    let changed = tuple_projection(&update, &defs, true, false, true, &mut replaced);
    let changed_text = bytes_equal(&replaced, b"\xe2\x88\x80 (w320_5 : Int) (w320_7 : Bool) (x : Int),\n  x = x");
    assert changed && changed_text;
    let mut kept: Vec<u8> = vec_new();
    let untouched = tuple_projection(b"\xe2\x88\x80 (r : MakotoPkg.m_rec.T_R) (x : Int),\n  ({ r with f_a := x }).f_b = true", &defs, true, false, true, &mut kept);
    let kept_text = bytes_equal(&kept, b"\xe2\x88\x80 (w320_5 : Int) (w320_7 : Bool) (x : Int),\n  w320_7 = true");
    assert untouched && kept_text;
    let mut ignored: Vec<u8> = vec_new();
    let disabled = tuple_projection(&update, &defs, true, false, false, &mut ignored);
    let wrong = tuple_projection(b"\xe2\x88\x80 (r : MakotoPkg.m_rec.T_R) (x : Int),\n  ({ r with f_b := x }).f_b = x", &defs, true, false, true, &mut ignored);
    assert !disabled && !wrong;
    let mut spans: [u64; 34] = [0; 34];
    spans[0] = 2;
    spans[2] = 1;
    spans[3] = 9;
    let mut dest: Vec<u8> = vec_new();
    let beyond = component(b"x", &spans, 5, &mut dest);
    let under = component(b"x", &spans, 1, &mut dest);
    let huge = component(b"x", &spans, 36, &mut dest);
    assert !beyond && !under && !huge && dest.len() == 0;
    let pred = b"\ndef m_rec.sf_check (x0_bytes : List Int) (x0_i : Int) (x0_j : Int) : Prop :=\n  True\n";
    let prefix = b"\xe2\x88\x80 (src : List Int) (i : Int)";
    let mut call: Vec<u8> = vec_new();
    let accepted = tuple_calls(b"(MakotoPkg.m_rec.sf_check src i (2 : Int))", &pred, &prefix, &mut call);
    let call_text = bytes_equal(&call, b"\xe2\x88\x80 (src : List Int) (i : Int) (w900_0 : Bool),\n  (w900_0 = true)");
    assert accepted && call_text;
    let mut denied: Vec<u8> = vec_new();
    let free = tuple_calls(b"(MakotoPkg.m_rec.sf_check src w0 (2 : Int))", &pred, &prefix, &mut denied);
    let wrong_type = tuple_calls(b"(MakotoPkg.m_rec.sf_check i i (2 : Int))", &pred, &prefix, &mut denied);
    let absent = tuple_calls(b"(MakotoPkg.m_rec.sf_other src i (2 : Int))", &pred, &prefix, &mut denied);
    assert !free && !wrong_type && !absent;
    let y = difference_open(b"(x - y)", 0);
    let missing = difference_open(b"(x - )", 0);
    let plus = difference_open(b"(x + y)", 0);
    let short = difference_open(b"(x - y", 0);
    assert y == 5 && missing == 0 && plus == 0 && short == 0;
    let mut first: Vec<u8> = vec_new();
    let permuted = permute_difference(&mut first, 2, b"x", b"y", b"z");
    let premise = bytes_equal(&first, b"(h2 : (z \xe2\x89\xa4 (x - y)) \xe2\x86\x92 (y \xe2\x89\xa4 (x - z))) \xe2\x86\x92\n  ");
    assert permuted && premise;
    let mut second: Vec<u8> = vec_new();
    let translated = translate_difference(&mut second, 3, b"x", b"u", b"y");
    let consequence = bytes_equal(&second, b"(h3 : (x \xe2\x89\xa4 u) \xe2\x86\x92 ((x - y) \xe2\x89\xa4 (u - y))) \xe2\x86\x92\n  ");
    assert translated && consequence;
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
echo 'Matched 491 tuple and order goals, rejected 15 mutations and ran twelve assertions in both modes.'


