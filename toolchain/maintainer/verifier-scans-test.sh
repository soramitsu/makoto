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
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-scan.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
pkg=${3:-$work/pkg}
mkdir "$pkg"
mkdir "$pkg/src"
cp "$here/Kamotsu.toml" "$here/Kotowari.toml" "$pkg/"
sed '/^\/\/ Only ENOENT/,$d' "$here/tools/files.mkt" > "$pkg/src/files.mkt"
sed '/^pub fn argument_absent/,$d' "$here/tools/files.spec.mkt" > "$pkg/src/files.spec.mkt"
{
    echo 'mod files;'
    echo 'use files::bytes_equal;'
    echo 'use files::append_bytes;'
    for name in arc_at arc_find arc_word arc_context_shape arc_range_names; do
        sed -n "/^fn $name(/,/^}/p" "$here/tools/derive.mkt"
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
# Every statement from the independently verified S0 native release.
test "${hash%% *}" = d6ec51846146dd93b259abd96c5f52f994e3aa7d0aa1687330403c8842c8ede0
# arc_word starts at dot+1 and now proves result >= its input.
# Removing this redundant comparison is safe only with that postcondition.
sed 's/if end <= dot || end > s.len()/if end > s.len()/' "$work/source" > "$work/short"
if cmp -s "$work/source" "$work/short"; then exit 1; fi
"$bin/makoto-derive" inventory-full "$work/short" > "$work/covered"
test -s "$work/covered"
for edit in 's/head < i || head > s.len() || s.len() - head < 12/head < i/' \
    's/finish <= body || finish > defs.len()/finish <= body/' \
    '/if calls >= 32/d' \
    '/^    ensures pos <= result$/d;s/if end <= dot || end > s.len()/if end > s.len()/'
do
    sed "$edit" "$work/source" > "$work/fault"
    if cmp -s "$work/source" "$work/fault"; then echo "Mutation absent: $edit" >&2; exit 1; fi
    rc=0
    "$bin/makoto-derive" inventory-full "$work/fault" > "$work/bad" 2> "$work/err" || rc=$?
    test "$rc" -eq 1
    test ! -s "$work/bad"
    grep -q '^Cannot establish main::arc_' "$work/err"
done
# Exercise the checks on actual definitions as well as their bounds.
sed '/^fn main() {}/,$d' "$work/source" > "$work/run"
cat >> "$work/run" <<'MKT'
fn main() uses alloc {
    let mut budget: [u64; 1] = [1];
    let good = arc_context_shape(b"MakotoPkg.m_a.sf_f", b"def m_a.sf_f :=\n  1\n\n", 1, &mut budget, false);
    assert good && budget[0] == 0;
    let spent = arc_context_shape(b"MakotoPkg.m_a.sf_f", b"def m_a.sf_f :=\n  1\n\n", 1, &mut budget, false);
    assert !spent;
    budget[0] = 1;
    let shallow = arc_context_shape(b"MakotoPkg.m_a.sf_f", b"def m_a.sf_f :=\n  1\n\n", 0, &mut budget, false);
    assert !shallow;
    let missing = arc_context_shape(b"MakotoPkg.m_a.sf_f", b"def m_a.sf_g :=\n  1\n\n", 1, &mut budget, false);
    assert !missing;
    budget[0] = 1;
    let ambiguous = arc_context_shape(b"MakotoPkg.m_a.sf_f", b"def m_a.sf_f :=\n  1\n\ndef m_a.sf_f :=\n  2\n\n", 1, &mut budget, false);
    assert !ambiguous;
    let declared = arc_range_names(b"MakotoPkg.m_a.sf_f", b"def m_a.sf_f :=\n  1\n\n");
    assert declared;
    let plain = arc_range_names(b"MakotoPkg.m_a.T_v", b"");
    assert plain;
    let constructor = arc_range_names(b"MakotoPkg.m_a.T_v.v_red", b"inductive m_a.T_v where\n");
    assert constructor;
    let absent = arc_range_names(b"MakotoPkg.m_a.T_v.v_red", b"");
    assert !absent;
    let wrong = arc_range_names(b"MakotoPkg.m_a.sf_f", b"def m_a.sf_g ");
    assert !wrong;
    let duplicate = arc_range_names(b"MakotoPkg.m_a.sf_f", b"def m_a.sf_f \ndef m_a.sf_f ");
    assert !duplicate;
    let truncated = arc_range_names(b"MakotoPkg.m_a.sf_", b"");
    assert !truncated;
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
echo 'Matched 87 verifier scan statements, proved a redundant guard and rejected four missing bounds and ran 12 assertions in both modes.'
