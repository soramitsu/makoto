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
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-model-weakening.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
pkg=${3:-$work/pkg}
mkdir "$pkg"
mkdir "$pkg/src"
cp "$here/Kamotsu.toml" "$here/Kotowari.toml" "$pkg/"
sed '/^\/\/ Only ENOENT/,$d' "$here/tools/files.mkt" > "$pkg/src/files.mkt"
sed '/^pub fn argument_absent/,$d' "$here/tools/files.spec.mkt" > "$pkg/src/files.spec.mkt"
cp "$here/src/lex.mkt" "$here/src/lex.spec.mkt" "$pkg/src/"
printf 'mod lex;\nmod files;\nmod renderer;\nfn main() {}\n' > "$pkg/src/main.mkt"
{
    echo 'use lex::digit;'
    echo 'use files::bytes_equal;'
    echo 'use files::append_bytes;'
    for name in out_byte mdl_cut mdl_uint mdl_has mdl_lookup mdl_word mdl_sub mdl_occurs mdl_header mdl_same_premises; do
        sed -n "/^fn $name(/,/^}/p" "$here/tools/renderer.mkt"
    done
    sed -n '/^pub fn model_weakening(/,/^}/p' "$here/tools/renderer.mkt"
} > "$work/group"
"$lift" < "$work/group" > "$pkg/src/renderer.mkt"
sed -n '/^pub fn model_weakening(/,$p' "$here/tools/renderer.spec.mkt" > "$pkg/src/renderer.spec.mkt"
"$bin/makoto-package" source "$pkg" > "$work/source"
"$bin/makoto-derive" inventory-full "$work/source" > "$work/archive"
compare_archive() {
    if command -v sha256sum >/dev/null 2>&1; then
        hash=$(sha256sum < "$work/archive")
    else
        hash=$(shasum -a 256 < "$work/archive")
    fi
    test "${hash%% *}" = "$1"
}
# Digests of the independently verified S0 native releases.
compare_archive 1e2b0eedc8467ac460ac480c676b9816fac058c564596b64f08f942274829227

# The cursor never moves before its starting position. The stronger
# contract proves these bounds even without the local comparisons.
variant() {
    sed "$1" "$work/source" > "$work/variant"
    if cmp -s "$work/source" "$work/variant"; then exit 1; fi
    "$bin/makoto-derive" inventory-full "$work/variant" > "$work/archive"
    compare_archive "$2"
}
variant 's/end < p || end >= names.len()/end >= names.len()/' \
    1fce564d012b167a7acf8eab9281b50f87e6b61ab401ea8693e2f4d146a1a9a1
variant 's/if p < i || p >= map.len()/if p >= map.len()/' \
    162be1c4f75a288a34ccad1a1c5a66285f2b3c47a2a6d6379f8bd1eb30891ec5
variant 's/if p < 3 || p >= ordinary.len()/if p >= ordinary.len()/' \
    35bc736d1cbdf9c823ea8ade3cd49ab1a12b0ad4493aa14265863545d6152a81
variant 's/if end1 < scan || end1 >= p/if end1 >= p/' \
    1983f95432daa7b94e0665771fa399dee09d08da74935ba35012633eaa962334
variant 's/ || left < key || right < next_key/ || right < next_key/' \
    fcc15c561bcccf63bcb8f557f8d8dc5895e13b4684550f5f81ded2d8a923b3f3
for edit in 's/if n >= 10000000 || s\[i\]/if s[i]/' \
    's/ || start > p { return false; }/ { return false; }/' \
    's/if p <= l || p > s.len() || bytes_equal/if p <= l || bytes_equal/' \
    '/if stop > q { return false; }/d' \
    '/^fn mdl_cut(/,/^}/s/ensures start <= result/ensures start < result/' \
    '/^fn mdl_cut(/,/^}/s/==> result <= s.len()/==> result < s.len()/' \
    's/end < p || end >= names.len()/end < p/' \
    's/p < i || p >= map.len()/p < i/' \
    's/end1 < scan || end1 >= p/end1 < scan/'
do
    sed "$edit" "$work/source" > "$work/fault"
    if cmp -s "$work/source" "$work/fault"; then echo "Mutation absent: $edit" >&2; exit 1; fi
    rc=0
    "$bin/makoto-derive" inventory-full "$work/fault" > "$work/bad" 2> "$work/err" || rc=$?
    test "$rc" -eq 1
    test ! -s "$work/bad"
    grep -Eq '^Cannot establish renderer::(mdl_[a-z_]+|model_weakening)#' "$work/err"
done
sed '/^fn main() {}/,$d' "$work/source" > "$work/run"
cat >> "$work/run" <<'MKT'
use renderer::model_weakening;
fn main() uses alloc {
    let plain = b"\xe2\x88\x80 (x : Int),\n  True";
    let added = b"\xe2\x88\x80 (x : Int),\n  (h1 : True) \xe2\x86\x92\n  True";
    let original = b"\xe2\x88\x80 (x : Int) (t : Int),\n  (h1 : x = t) \xe2\x86\x92\n  t = t";
    let renamed = b"\xe2\x88\x80 (x : Int) (t : Bool) (z9 : Int),\n  (h1 : t) \xe2\x86\x92\n  (h2 : x = z9) \xe2\x86\x92\n  z9 = z9";
    let premise = model_weakening(&plain, &added);
    assert premise;
    let ok = model_weakening(&original, &renamed);
    assert ok;
    let equal = model_weakening(&original, &original);
    assert !equal;
    let backwards = model_weakening(&renamed, &original);
    assert !backwards;
    let truncated = model_weakening(&plain, &added[0..added.len() - 1]);
    assert !truncated;
    let empty = model_weakening(b"", b"");
    assert !empty;
    let duplicate = model_weakening(&plain, b"\xe2\x88\x80 (x : Int) (x : Int),\n  (h1 : True) \xe2\x86\x92\n  True");
    assert !duplicate;
    let leading_zero = model_weakening(&plain, b"\xe2\x88\x80 (x : Int),\n  (h01 : True) \xe2\x86\x92\n  True");
    assert !leading_zero;
    let broken = model_weakening(&plain, b"\xe2\x88\x80 (x : Int),\n  (h1 : True) \xe2\x86");
    assert !broken;
    let changed = model_weakening(&plain, b"\xe2\x88\x80 (x : Int),\n  (h1 : True) \xe2\x86\x92\n  False");
    assert !changed;
}
MKT
sed -n '/^#file lex/,$p' "$work/source" >> "$work/run"
for tool in makoto-seed makoto-checked; do
    "$bin/$tool" < "$work/run" > "$work/run.c"
    set -- -std=c11 -Werror=return-type -O1
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" "$@" "$work/run.c" -o "$work/program"
    "$work/program"
done
echo 'Matched 829 model statements and five verified variants, rejected nine mutations and ran ten assertions in both modes.'
