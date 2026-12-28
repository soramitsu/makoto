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
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-pairs.XXXXXXXX")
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
    for name in token_bytes u_symbol balanced letters declared_type option_declared \
        case_definition transport_name writes_guard finished_pair offsets_row; do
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
test "${hash%% *}" = d2bf82535132b93c857b89731707543d672d7d41d777f653c883e334662a99a1
for edit in 's/at == 0 || a > b/at == 0/' \
    's/ || b - a >= end - at - 4//' \
    '/invariant found <= defs.len()/d' \
    '/invariant start <= p/d' \
    's/a >= b || b > s.len() || b - a <= 1/a >= b || b - a <= 1/' \
    's/ || r > s.len() || r - l < 8/ || r - l < 8/' \
    's/end >= r || r - end <= 5/r - end <= 5/' \
    's/end >= r || r - end <= 6/r - end <= 6/' \
    '/if first > goal || goal > s.len() || s.len() > 262143/d' \
    's/y < stop \&\& stop - y > 3/stop - y > 3/'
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
    let valid = b"namespace MakotoPkg\ndef f := true\nend MakotoPkg\n";
    let entry = case_definition(&valid, b"f");
    let unknown = case_definition(&valid, b"fx");
    let duplicate = case_definition(b"namespace MakotoPkg\ndef f := 0\ndef f := 1\nend MakotoPkg\n", b"f");
    let open = case_definition(b"namespace MakotoPkg\ndef f := true\n", b"f");
    let outside = case_definition(b"def f := true\n", b"f");
    assert entry == 25 && unknown == 0;
    assert duplicate == 0 && open == 0 && outside == 0;
    let relation = b"((x) \xe2\x88\xa7 (y))";
    let pair = finished_pair(&relation, 0, relation.len(), true);
    let wrong = finished_pair(&relation, 0, relation.len(), false);
    let truncated = finished_pair(&relation, 0, relation.len() - 1, true);
    let invalid = finished_pair(&relation, 0, 18446744073709551615, true);
    assert pair == 4 && wrong == 0;
    assert truncated == 0 && invalid == 0;
    let numeric = b"\xe2\x88\x80 (x0_a : Int),\n  (h0 : x0_a = 42) \xe2\x86\x92\n  x0_a = 42";
    let ty = option_declared(&numeric, 20, 43, 47, b"Int");
    let swapped = option_declared(&numeric, 20, 47, 43, b"Int");
    let mistyped = option_declared(&numeric, 20, 43, 47, b"Bool");
    assert ty && !swapped && !mistyped;
    let local = transport_name(&numeric, 43, 47);
    let beyond = transport_name(&numeric, 43, 18446744073709551615);
    let short = transport_name(b"cr", 0, 2);
    assert local && !beyond && !short;
    let selected = offsets_row(&numeric, 20, 43, b"", b"42", b"Int");
    let missing = offsets_row(&numeric, 20, 43, b"", b"24", b"Int");
    let unsafe_goal = offsets_row(&numeric, 20, 18446744073709551615, b"", b"42", b"Int");
    assert selected == 26 && missing == 0 && unsafe_goal == 0;
    let branch = b"\xe2\x88\x80 (x0_a : Bool),\n  ((x0_a = true) \xe2\x86\x92 (x0_a = false))";
    let guard = writes_guard(&branch, 21, 22, 54);
    let shifted = writes_guard(&branch, 21, 21, 54);
    assert guard == 35 && shifted == 0;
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
echo 'Matched 177 definition and guard goals, rejected ten mutations and ran eight assertions in both modes.'

